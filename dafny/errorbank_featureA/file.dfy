
/*
===============================================================================
PNActive — Error registration and automatic review scheduling
Dafny 4.x
===============================================================================

PURPOSE
-------

Specify, implement and verify the feature:

  "Registar um erro e agendar a revisão automática"

The ErrorBank class represents a slice of a centralized data model.

The operation Save is atomic:
  - If all preconditions for registration are satisfied and the scheduler
    is available, one error and exactly one pending review are created.
  - Otherwise, the state of the ErrorBank remains unchanged.

TIME MODEL
----------

Time is represented by an integer containing seconds since the Unix epoch.

The caller supplies the current instant through the parameter now.
The system does not read a clock.

BR-07: review.dueAt = recordedAt + REVIEW_DELAY.
       This is exactly 86,400 seconds, not a calendar-day calculation.

BR-08: error registration and review scheduling are atomic.

UC-02 ext: missing topics, invalid topics, unavailable scheduling and
           cancellation must not leave partially persisted data.

===============================================================================
BDD TRACEABILITY TABLE
===============================================================================

BDD step / requirement                         Dafny element
-------------------------------------------------------------------------------
Context:
Tiago has an authenticated session             OUT OF SCOPE: authentication
The clinical topic catalog contains both       ErrorBank constructor,
topics                                         catalog field

Scenario 1:
Given: starts registration at 27/11/2026       Scenario_RegisterError()
       13:10                                   now constant
When: selects "Insuficiência cardíaca"         Some(topic)
When: writes the note                          note parameter
When: confirms registration                    Save()
Then: error is stored                          errors sequence
Then: correct topic                            RecordedError.topic
Then: date is 27/11/2026                        RecordedError.recordedAt
Then: review due 28/11/2026 13:10               Review.dueAt
                                                BR-07
Then: confirmation received                     Result.Ok(id)

Scenario 2:
Given: starts a new registration                Scenario_MissingTopic()
Given: writes a note                             note parameter
But: does not select a topic                     None
When: confirms registration                      Save()
Then: no error is stored                         Save() failure contract
Then: mandatory topic message                    Failure(reason)
Then: no review is scheduled                     errors unchanged
                                                UC-02 ext

Scenario 3:
Given: selects a clinical topic                  Scenario_CancelRegistration()
When: cancels registration                       Cancel()
Then: no error is stored                         errors unchanged
Then: no review is scheduled                     errors unchanged
                                                UC-02 ext

Scenario 4:
Given: selects a clinical topic                  Some(topic)
Given: scheduler is unavailable                  schedulerAvailable = false
When: confirms registration                      Save()
Then: no error is stored                         BR-08
Then: no review is scheduled                     BR-08
Then: failure is reported                        Failure(reason)

Additional negative case:
Topic is not in the catalog                      Scenario_InvalidTopic()

Additional identity case:
Two errors have the same topic                   Scenario_DistinctIds()
Both receive different IDs                       nextId allocation

GLOBAL INVARIANTS
-------------------------------------------------------------------------------
Every error topic belongs to the catalog         Valid(), conjunct 1
Every review has the correct due instant         Valid(), conjunct 2
All error IDs are unique                         Valid(), conjunct 3
The ID allocator cannot reuse an ID              Valid(), conjunct 4

===============================================================================
*/

module PNActiveErrorBank {

  // --------------------------------------------------------------------------
  // GLOBAL BUSINESS CONSTANT
  // --------------------------------------------------------------------------

  /*
   * WHAT:
   * The exact delay between recording an error and its automatic review.
   *
   * WHY:
   * BR-07 specifies an interval of exactly 24 hours.
   * Using seconds avoids ambiguities involving calendar days, daylight-saving
   * transitions and local time zones.
   */
  const REVIEW_DELAY: int := 86400


  // --------------------------------------------------------------------------
  // SHARED DOMAIN DATATYPES
  // --------------------------------------------------------------------------

  /*
   * WHAT:
   * Represents an optional value.
   *
   * WHY:
   * A clinical topic may be missing when the user confirms registration.
   * None represents the absence of a selection; Some represents a selection.
   *
   * This explicit representation prevents a missing topic from being
   * confused with an empty string.
   */
  datatype Option<T> =
      None
    | Some(value: T)


  /*
   * WHAT:
   * Represents the lifecycle status of an automatic review.
   *
   * WHY:
   * Every registered error has exactly one review.
   * A review is initially Pending and may subsequently become Reviewed.
   */
  datatype ReviewStatus =
      Pending
    | Reviewed


  /*
   * WHAT:
   * Represents one scheduled review.
   *
   * dueAt is the absolute instant at which the review becomes due.
   * status indicates whether the review has been completed.
   *
   * WHY:
   * Keeping the due instant and status together ensures that each error
   * has exactly one associated review.
   */
  datatype Review = Review(
    dueAt: int,
    status: ReviewStatus
  )


  /*
   * WHAT:
   * Represents one persisted error in the ErrorBank.
   *
   * Fields:
   *   id         - unique identifier;
   *   topic      - exactly one clinical topic;
   *   note       - the user's explanation of the error;
   *   recordedAt - instant at which the error was registered;
   *   review     - exactly one associated review.
   *
   * WHY:
   * The datatype groups all information that must be persisted atomically.
   * In particular, a review cannot be independently omitted from an error.
   */
  datatype RecordedError = RecordedError(
    id: int,
    topic: string,
    note: string,
    recordedAt: int,
    review: Review
  )


  /*
   * WHAT:
   * Represents the result of an operation.
   *
   * Ok(id) means that registration succeeded and returns the new ID.
   * Failure(reason) means that registration did not succeed.
   *
   * WHY:
   * Explicit results make business failures observable without exceptions.
   * They also allow scenarios to verify the messages returned to the caller.
   */
  datatype Result =
      Ok(id: int)
    | Failure(reason: string)



  // ==========================================================================
  // ERROR BANK
  // ==========================================================================

  /*
   * WHAT:
   * The centralized ErrorBank model.
   *
   * WHY:
   * The class owns the catalog, persisted errors and ID allocator.
   * Error registration and review scheduling therefore operate on one
   * authoritative state.
   *
   * All state-changing operations preserve Valid().
   */
  class ErrorBank {

    // ------------------------------------------------------------------------
    // FIELDS
    // ------------------------------------------------------------------------

    /*
     * WHAT:
     * The fixed set of clinical topics accepted by this bank.
     *
     * WHY:
     * An error cannot be registered with a topic outside the configured
     * clinical catalog.
     *
     * The catalog is initialized by the constructor and never modified.
     */
    var catalog: set<string>

    /*
     * WHAT:
     * The sequence of persisted errors.
     *
     * WHY:
     * A sequence gives registration a precise append-only interpretation.
     * It also allows us to specify that existing records remain unchanged.
     *
     * Each element contains its own review.
     */
    var errors: seq<RecordedError>

    /*
     * WHAT:
     * The next available error identifier.
     *
     * WHY:
     * IDs are allocated monotonically.
     * This makes it possible to prove that a newly registered error has an
     * identifier different from every previously registered error.
     */
    var nextId: int


    // ------------------------------------------------------------------------
    // CLASS INVARIANT
    // ------------------------------------------------------------------------

    /*
     * WHAT:
     * The global validity predicate for the ErrorBank.
     *
     * WHY:
     * It defines the states that the system is allowed to reach.
     *
     * Every public operation requires this predicate and re-establishes it.
     *
     * The first three conjuncts are the requested domain invariants.
     * The fourth is the allocator invariant needed to prove fresh IDs.
     */
    ghost predicate Valid()
      reads this
    {
      // INVARIANT 1:
      // Every persisted error has a topic belonging to the catalog.
      //
      // WHY:
      // Prevents invalid clinical topics from entering the central model.
      (forall e: RecordedError ::
        e in errors ==> e.topic in catalog
      )

      &&

      // INVARIANT 2:
      // Every review is due exactly REVIEW_DELAY seconds after recording.
      //
      // WHY:
      // Enforces BR-07 for every persisted error, independently of the
      // operation that created it.
      (forall e: RecordedError ::
        e in errors ==>
          e.review.dueAt == e.recordedAt + REVIEW_DELAY
      )

      &&

      // INVARIANT 3:
      // No two positions in the errors sequence contain the same ID.
      //
      // WHY:
      // Guarantees the uniqueness of persisted error identifiers.
      (forall i: int, j: int ::
        0 <= i < j < |errors| ==>
          errors[i].id != errors[j].id
      )

      &&

      // INVARIANT 4:
      // Every existing ID is smaller than the next available ID.
      //
      // WHY:
      // This establishes that nextId is fresh.
      // Consequently, allocating nextId cannot duplicate an existing ID.
      (forall e: RecordedError ::
        e in errors ==> e.id < nextId
      )
    }


    // ------------------------------------------------------------------------
    // CONSTRUCTOR
    // ------------------------------------------------------------------------

    /*
     * WHAT:
     * Creates an empty ErrorBank with a fixed clinical catalog.
     *
     * BDD:
     * "E o catálogo de temas clínicos inclui
     *  'Insuficiência cardíaca' e 'Insuficiência renal aguda'"
     *
     * WHY:
     * A new bank starts without registered errors.
     * The allocator starts at zero.
     *
     * The constructor establishes the class invariant.
     */
    constructor(initialCatalog: set<string>)

      ensures catalog == initialCatalog
      ensures errors == []
      ensures nextId == 0
      ensures Valid()

    {
      catalog := initialCatalog;
      errors := [];
      nextId := 0;
    }


    // =========================================================================
    // CORE BUSINESS OPERATIONS
    // =========================================================================

    /*
     * WHAT:
     * Attempts to register an error and schedule its automatic review.
     *
     * PARAMETERS:
     *   topic              - optional clinical topic;
     *   note               - explanation of the error;
     *   now                - caller-supplied current instant;
     *   schedulerAvailable - external scheduler availability.
     *
     * WHY:
     * This is the single operation responsible for both persistence and
     * scheduling.
     *
     * BR-07:
     *   dueAt = now + REVIEW_DELAY.
     *
     * BR-08:
     *   Either the error and its review are both persisted, or neither is.
     *
     * Failure cases:
     *   1. No topic was selected.
     *   2. The selected topic is not in the catalog.
     *   3. The scheduler is unavailable.
     *
     * FRAME CONDITIONS:
     *   - The catalog never changes.
     *   - On success, errors receives exactly one appended element.
     *   - On failure, errors is unchanged.
     *   - nextId changes only on success.
     */
      method Save(
      topic: Option<string>,
      note: string,
      now: int,
      schedulerAvailable: bool
    ) returns (result: Result)

      requires Valid()

      
      // MISSING TOPIC
      ensures topic.None? ==>
        result == Failure("A seleção de um tema é obrigatória.")

      // INVALID TOPIC
      ensures topic.Some? && topic.value !in catalog ==>
        result == Failure(
          "O tema clínico selecionado não pertence ao catálogo."
        )

      // SCHEDULER UNAVAILABLE
      ensures topic.Some? && topic.value in catalog && !schedulerAvailable ==>
        result == Failure(
          "A gravação falhou: serviço de agendamento indisponível."
        )

      // SUCCESS
      ensures topic.Some? && topic.value in catalog && schedulerAvailable ==>
        result == Ok(old(nextId))

      modifies this

      // The class invariant holds after both successful and failed calls.
      ensures Valid()

      // The clinical catalog is immutable.
      ensures catalog == old(catalog)

      // SUCCESS: exactly one new error is appended.
      ensures result.Ok? ==>
        |errors| == |old(errors)| + 1

      // SUCCESS: every previously persisted error remains unchanged.
      ensures result.Ok? ==>
        errors[..|old(errors)|] == old(errors)

      // SUCCESS: the new identifier is the identifier returned to the caller.
      ensures result.Ok? ==>
        errors[|old(errors)|].id == result.id

      // SUCCESS: the new error has the selected clinical topic.
      ensures result.Ok? ==>
        (match topic
          case Some(t) => errors[|old(errors)|].topic == t
          case None => false
        )

      // SUCCESS: the note is persisted exactly as supplied.
      ensures result.Ok? ==>
        errors[|old(errors)|].note == note

      // SUCCESS: recording uses the caller-supplied instant.
      ensures result.Ok? ==>
        errors[|old(errors)|].recordedAt == now

      // SUCCESS: exactly one pending review exists for the new error.
      ensures result.Ok? ==>
        errors[|old(errors)|].review.status == Pending

      // SUCCESS: the review is due at the exact required instant.
      // REQ: BR-07.
      ensures result.Ok? ==>
        errors[|old(errors)|].review.dueAt ==
          now + REVIEW_DELAY

      // SUCCESS: the allocator advances exactly once.
      ensures result.Ok? ==>
        nextId == old(nextId) + 1

      // FAILURE: absolutely no error data is changed.
      // REQ: BR-08 / UC-02 ext.
      ensures result.Failure? ==>
        errors == old(errors)

      // FAILURE: the allocator is not advanced.
      ensures result.Failure? ==>
        nextId == old(nextId)

    {
      // ----------------------------------------------------------------------
      // WHEN: inspect the optional topic.
      // ----------------------------------------------------------------------

      match topic {

        // BDD:
        // "Mas não seleciona nenhum tema"
        //
        // UC-02 ext:
        // A missing topic must reject registration without modifying state.
        case None =>

          result := Failure(
            "A seleção de um tema é obrigatória."
          );


        // --------------------------------------------------------------------
        // WHEN: a topic has been selected.
        // --------------------------------------------------------------------

        case Some(selectedTopic) =>

          // --------------------------------------------------------------
          // Validate the selected topic against the fixed catalog.
          // --------------------------------------------------------------

          if selectedTopic !in catalog {

            // Negative case:
            // A topic that does not belong to the catalog is rejected.
            //
            // No mutation is performed.
            result := Failure(
              "O tema clínico selecionado não pertence ao catálogo."
            );

          }

          // --------------------------------------------------------------
          // Check the external scheduling service.
          // --------------------------------------------------------------

          else if !schedulerAvailable {

            // BDD:
            // "O serviço de agendamento de revisões está indisponível"
            //
            // BR-08:
            // Do not persist the error when its review cannot be scheduled.
            //
            // No mutation is performed.
            result := Failure(
              "A gravação falhou: serviço de agendamento indisponível."
            );

          }

          // --------------------------------------------------------------
          // All validation conditions are satisfied.
          // --------------------------------------------------------------

          else {

            // Capture the current allocator value.
            //
            // This identifier is fresh because Valid() establishes that
            // every existing identifier is smaller than nextId.
            var freshId := nextId;

            // Create the review before changing the persistent state.
            //
            // BR-07:
            // The due instant is calculated using seconds, not calendar days.
            var newReview := Review(
              now + REVIEW_DELAY,
              Pending
            );

            // Construct the complete error.
            //
            // The review is part of the same immutable record.
            var newError := RecordedError(
              freshId,
              selectedTopic,
              note,
              now,
              newReview
            );

            // ----------------------------------------------------------
            // ATOMIC COMMIT
            // ----------------------------------------------------------
            //
            // BR-08:
            // The complete error, including its review, is appended in one
            // state transition.
            //
            // There is no intermediate state containing an error without
            // its associated review.
            errors := errors + [newError];

            // Advance the identifier allocator.
            nextId := nextId + 1;

            // Return the identifier as confirmation of successful saving.
            result := Ok(freshId);
          }
      }
    }


    /*
     * WHAT:
     * Cancels an unconfirmed registration.
     *
     * BDD:
     * "Quando cancela o registo"
     *
     * WHY:
     * Cancellation occurs before confirmation, so it must not create
     * persistent errors or reviews.
     *
     * This operation deliberately does not modify any field.
     *
     * FRAME CONDITIONS:
     *   - catalog is unchanged;
     *   - errors is unchanged;
     *   - nextId is unchanged.
     */
    method Cancel() returns (result: Result)

      requires Valid()

      // No modifies clause is necessary: this method changes no state.

      ensures Valid()
      ensures result == Failure("Registo cancelado.")
      ensures catalog == old(catalog)
      ensures errors == old(errors)
      ensures nextId == old(nextId)

    {
      // BDD:
      // "Então nenhum erro novo fica guardado no Banco de Erros"
      //
      // BDD:
      // "E não é agendada nenhuma revisão"
      //
      // Cancellation is represented by a failure result.
      // No persistent operation is performed.
      result := Failure("Registo cancelado.");
    }



    // =========================================================================
    // EXECUTABLE BDD SCENARIOS
    // =========================================================================

    /*
     * WHAT:
     * Executes the successful registration scenario.
     *
     * BDD:
     *   Given: Tiago starts registration on 27/11/2026 at 13:10.
     *   When:  selects "Insuficiência cardíaca".
     *   When:  writes the specified note.
     *   When:  confirms registration.
     *   Then:  the error is stored.
     *   Then:  the topic and recording instant are correct.
     *   Then:  a review is scheduled for 28/11/2026 at 13:10.
     *   Then:  confirmation is returned.
     *
     * WHY:
     * This scenario checks all success postconditions against concrete values.
     */
    method Scenario_RegisterError()

      requires Valid()

      modifies this

      ensures Valid()
      requires "Insuficiência cardíaca" in catalog
      ensures catalog == old(catalog)

      // Exactly one error is added.
      ensures |errors| == |old(errors)| + 1

      // All previous errors remain unchanged.
      ensures errors[..|old(errors)|] == old(errors)

    {
      // GIVEN:
      // 27/11/2026 13:10 UTC.
      //
      // Unix timestamp in seconds.
      //
      // The UTC assumption is documented below.
      var now: int := 1795785000;

      // GIVEN:
      // Tiago selects the clinical topic.
      var selectedTopic: Option<string> :=
        Some("Insuficiência cardíaca");

      // GIVEN:
      // Tiago writes the note.
      var note: string :=
        "Confundi critérios major e minor de Framingham";

      // Preserve the original state to check the BDD Then steps.
      var previousErrors := errors;
      var expectedId := nextId;

      // WHEN:
      // Tiago confirms registration.
      var result := Save(
        selectedTopic,
        note,
        now,
        true
      );

      // THEN:
      // The operation confirms successful registration.
      assert result == Ok(expectedId);

      // THEN:
      // Exactly one error has been appended.
      assert |errors| == |previousErrors| + 1;

      // THEN:
      // All previous records remain unchanged.
      assert errors[..|previousErrors|] == previousErrors;

      // Obtain the newly persisted error.
      var saved := errors[|previousErrors|];

      // THEN:
      // The correct clinical topic was saved.
      assert saved.topic == "Insuficiência cardíaca";

      // THEN:
      // The note was saved exactly as written.
      assert saved.note ==
        "Confundi critérios major e minor de Framingham";

      // THEN:
      // The recorded instant corresponds to 27/11/2026 13:10 UTC.
      assert saved.recordedAt == 1795785000;

      // THEN:
      // The review has Pending status.
      assert saved.review.status == Pending;

      // THEN:
      // The review is due exactly 24 hours after registration.
      //
      // 28/11/2026 13:10 UTC.
      assert saved.review.dueAt == 1795871400;

      // THEN:
      // The review is attached to the same persisted error.
      assert saved.review ==
        Review(1795871400, Pending);

      // THEN:
      // The returned ID identifies the persisted error.
      assert saved.id == expectedId;

      // Confirmation is represented by Result.Ok(expectedId).
    }


    /*
     * WHAT:
     * Executes the scenario where the user confirms without selecting
     * a clinical topic.
     *
     * BDD:
     *   Given: Tiago starts a new registration.
     *   Given: he writes "Dose de amiodarona".
     *   But:   he does not select a topic.
     *   When:  he confirms registration.
     *   Then:  no error is saved.
     *   Then:  the mandatory-topic message is returned.
     *   Then:  no review is scheduled.
     *
     * WHY:
     * Demonstrates that a missing mandatory topic prevents persistence.
     */
    method Scenario_MissingTopic()

      requires Valid()

      modifies this

      ensures Valid()
      ensures catalog == old(catalog)
      ensures errors == old(errors)
      ensures nextId == old(nextId)

    {
      // GIVEN:
      // The user writes a note.
      var note := "Dose de amiodarona";

      // GIVEN:
      // No clinical topic has been selected.
      var missingTopic: Option<string> := None;

      // Capture the original state.
      var previousErrors := errors;
      var previousNextId := nextId;

      // WHEN:
      // The user confirms registration.
      var result := Save(
        missingTopic,
        note,
        1795785000,
        true
      );

      // THEN:
      // Registration is rejected with the mandatory-topic message.
      assert result ==
        Failure("A seleção de um tema é obrigatória.");

      // THEN:
      // No error has been persisted.
      assert errors == previousErrors;

      // THEN:
      // The identifier allocator has not advanced.
      assert nextId == previousNextId;

      // THEN:
      // No review has been scheduled.
      //
      // Reviews exist only as part of persisted RecordedError values.
      assert errors == previousErrors;
    }


    /*
     * WHAT:
     * Executes the cancellation scenario.
     *
     * BDD:
     *   Given: Tiago selects "Insuficiência cardíaca".
     *   When:  he cancels registration.
     *   Then:  no error is stored.
     *   Then:  no review is scheduled.
     *
     * WHY:
     * Confirms that cancellation before confirmation has no persistent
     * consequences.
     */
    method Scenario_CancelRegistration()

      requires Valid()

      modifies this

      ensures Valid()
      ensures catalog == old(catalog)
      ensures errors == old(errors)
      ensures nextId == old(nextId)

    {
      // GIVEN:
      // A valid topic is selected.
      var selectedTopic :=
        Some("Insuficiência cardíaca");

      // Preserve the current persistent state.
      var previousErrors := errors;
      var previousNextId := nextId;

      // WHEN:
      // The user cancels the registration.
      var result := Cancel();

      // THEN:
      // The result indicates cancellation.
      assert result == Failure("Registo cancelado.");

      // THEN:
      // No new error is persisted.
      assert errors == previousErrors;

      // THEN:
      // No identifier is consumed.
      assert nextId == previousNextId;

      // THEN:
      // No review is scheduled.
      assert errors == previousErrors;
    }


    /*
     * WHAT:
     * Executes the scheduler-unavailable scenario.
     *
     * BDD:
     *   Given: a valid topic has been selected.
     *   Given: the review scheduler is unavailable.
     *   When:  registration is confirmed.
     *   Then:  no error is persisted.
     *   Then:  no review is scheduled.
     *   Then:  a failure message is returned.
     *
     * WHY:
     * This is the principal atomicity test.
     *
     * BR-08:
     * An error cannot be persisted without its associated review.
     */
    method Scenario_SchedulerUnavailable()

      requires Valid()
      requires "Insuficiência cardíaca" in catalog
      modifies this

      ensures Valid()
      ensures catalog == old(catalog)
      ensures errors == old(errors)
      ensures nextId == old(nextId)

    {
      // GIVEN:
      // A valid clinical topic has been selected.
      var selectedTopic :=
        Some("Insuficiência cardíaca");

      // GIVEN:
      // The user has supplied the note.
      var note :=
        "Confundi critérios major e minor de Framingham";

      // GIVEN:
      // The scheduler is unavailable.
      var schedulerAvailable: bool := false;

      // Preserve the original persistent state.
      var previousErrors := errors;
      var previousNextId := nextId;

      // WHEN:
      // The user confirms registration.
      var result := Save(
        selectedTopic,
        note,
        1795785000,
        schedulerAvailable
      );

      // THEN:
      // A failure message is returned.
      assert result ==
        Failure(
          "A gravação falhou: serviço de agendamento indisponível."
        );

      // THEN:
      // No error has been persisted.
      assert errors == previousErrors;

      // THEN:
      // The identifier allocator has not advanced.
      assert nextId == previousNextId;

      // THEN:
      // No review has been scheduled.
      //
      // Because the review is a component of RecordedError, the absence
      // of a new error also establishes the absence of a new review.
      assert errors == previousErrors;
    }


    /*
     * WHAT:
     * Tests rejection of a topic that is not in the clinical catalog.
     *
     * WHY:
     * The topic must be both present and valid.
     * Selecting an arbitrary string must never bypass catalog validation.
     *
     * This is an additional negative test, beyond the supplied BDD scenarios.
     */
    method Scenario_InvalidTopic()

      requires Valid()
      requires "Diabetes mellitus" !in catalog
      modifies this

      ensures Valid()
      ensures catalog == old(catalog)
      ensures errors == old(errors)
      ensures nextId == old(nextId)

    {
      // GIVEN:
      // A topic that is not present in the catalog.
      var invalidTopic :=
        Some("Diabetes mellitus");

      var previousErrors := errors;
      var previousNextId := nextId;

      // WHEN:
      // The user attempts to save the error.
      var result := Save(
        invalidTopic,
        "Nota de teste",
        1795785000,
        true
      );

      // THEN:
      // The invalid topic is rejected.
      assert result ==
        Failure(
          "O tema clínico selecionado não pertence ao catálogo."
        );

      // THEN:
      // Nothing is persisted.
      assert errors == previousErrors;

      // THEN:
      // No ID is consumed.
      assert nextId == previousNextId;
    }


    /*
     * WHAT:
     * Registers two errors using the same clinical topic.
     *
     * WHY:
     * Different errors may legitimately have the same topic.
     * Their identifiers must nevertheless remain distinct.
     *
     * This tests identifier uniqueness independently of topic uniqueness.
     */
    method Scenario_DistinctIds()

      requires Valid()
      requires "Insuficiência cardíaca" in catalog
      modifies this

      ensures Valid()
      ensures catalog == old(catalog)
      ensures |errors| == |old(errors)| + 2
      ensures errors[..|old(errors)|] == old(errors)

    {
      // GIVEN:
      // Both registrations use the same valid clinical topic.
      var topic :=
        Some("Insuficiência cardíaca");

      // Capture the original state.
      var previousErrors := errors;

      // First registration.
      var firstResult := Save(
        topic,
        "Primeiro erro",
        1795785000,
        true
      );

      // THEN:
      // The first registration succeeds.
      assert firstResult.Ok?;

      // Extract the identifier returned by the first registration.
      var firstId := firstResult.id;

      // Second registration.
      var secondResult := Save(
        topic,
        "Segundo erro",
        1795871400,
        true
      );

      // THEN:
      // The second registration also succeeds.
      assert secondResult.Ok?;

      // Extract the second identifier.
      var secondId := secondResult.id;

      // THEN:
      // Both errors have different identifiers.
      assert firstId != secondId;

      // THEN:
      // Both errors were persisted.
      assert |errors| == |previousErrors| + 2;

      // THEN:
      // All errors that existed before these registrations are unchanged.
      assert errors[..|previousErrors|] == previousErrors;

      // THEN:
      // Both new errors have the same topic.
      assert errors[|previousErrors|].topic ==
        "Insuficiência cardíaca";

      assert errors[|previousErrors| + 1].topic ==
        "Insuficiência cardíaca";

      // THEN:
      // Their IDs are different.
      assert errors[|previousErrors|].id !=
        errors[|previousErrors| + 1].id;
    }

  } // End ErrorBank



  // ==========================================================================
  // EXECUTABLE ENTRY POINT
  // ==========================================================================

  /*
   * WHAT:
   * Main executes all BDD scenarios and additional negative tests.
   *
   * WHY:
   * A single entry point allows the complete example to be executed as
   * a Dafny program.
   *
   * The bank is initialized with the two topics from the BDD context.
   */
  method Main()
  {
    // GIVEN:
    // The clinical catalog includes the two required topics.
    var bank := new ErrorBank({
      "Insuficiência cardíaca",
      "Insuficiência renal aguda"
    });

    // Scenario 1:
    // Successful registration and automatic review scheduling.
    bank.Scenario_RegisterError();

    // Scenario 2:
    // Missing mandatory clinical topic.
    bank.Scenario_MissingTopic();

    // Scenario 3:
    // Cancellation before confirmation.
    bank.Scenario_CancelRegistration();

    // Scenario 4:
    // Atomicity when the scheduler is unavailable.
    bank.Scenario_SchedulerUnavailable();

    // Additional negative case:
    // Topic outside the clinical catalog.
    bank.Scenario_InvalidTopic();

    // Additional identity case:
    // Two errors with the same topic receive different IDs.
    bank.Scenario_DistinctIds();

    // FINAL ASSERTION:
    // The global invariant still holds after every scenario.
    assert bank.Valid();
  }

} // End PNActiveErrorBank module
