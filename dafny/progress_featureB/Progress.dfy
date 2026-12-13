// ============================================================================
// PNActive - Deliverable 3 - Feature B: Weekly progress calculation (UC-03)
// Self-contained module: no imports, time is a plain integer in seconds.
// Every contract clause carries a "REQ:" tag used by the traceability table.
// ============================================================================
module Progress {

  // --------------------------------------------------------------------------
  // Types
  // --------------------------------------------------------------------------

  datatype Option<T> = None | Some(value: T)

  // A study block already recorded by UC-01.
  // REQ: BR-12 (each block belongs to exactly one candidate: owner)
  datatype Block = Block(owner: nat, start: int, duration: nat, questions: nat)

  // The two kinds of weekly goal (UC-03 step 3).
  datatype Metric = StudyTime | Questions

  // Weekly goals. The time goal is in seconds. Each goal is optional and
  // independent of the other.
  // REQ: BR-11 (a goal may exist for only one type)
  datatype Goals = Goals(timeGoal: Option<nat>, questionsGoal: Option<nat>)

  // The week is passed in, not computed as start + 7*86400: a Lisbon week has
  // 167 or 169 hours when the clocks change.
  // REQ: BR-09 (week boundaries), assumption on daylight saving
  datatype Week = Week(start: int, end: int)

  // One line of the progress screen: the raw volume and, if a goal exists,
  // the percentage of that goal.
  datatype Line = Line(achieved: nat, percentage: Option<nat>)
  datatype Report = Report(time: Line, questions: Line)

  // --------------------------------------------------------------------------
  // Specification functions
  // --------------------------------------------------------------------------

  // REQ: BR-09 (Monday 00:00 inclusive to next Monday 00:00 exclusive)
  ghost predicate ValidWeek(w: Week) {
    w.start < w.end
  }

  // REQ: US-14 (goals must be > 0)
  ghost predicate ValidGoal(g: Option<nat>) {
    g.Some? ==> g.value > 0
  }

  ghost predicate ValidGoals(g: Goals) {
    ValidGoal(g.timeGoal) && ValidGoal(g.questionsGoal)
  }

  // A block counts for the candidate's week iff it is the candidate's own
  // block (BR-12) and it STARTS inside the half-open interval (BR-09).
  // A block that crosses the week boundary counts in the week where it starts,
  // as the BDD scenarios of UC-03 imply.
  // REQ: BR-09, BR-12
  predicate Counts(b: Block, candidate: nat, w: Week) {
    b.owner == candidate && w.start <= b.start < w.end
  }

  function Value(b: Block, m: Metric): nat {
    match m
    case StudyTime => b.duration
    case Questions => b.questions
  }

  // Total of metric m over the blocks that count. Defined from the end of
  // the sequence so that a left-to-right loop matches it directly.
  // REQ: UC-03 step 2, BR-09, BR-12
  function Achieved(blocks: seq<Block>, candidate: nat, w: Week, m: Metric): nat
  {
    if |blocks| == 0 then 0
    else
      var last := blocks[|blocks| - 1];
      Achieved(blocks[..|blocks| - 1], candidate, w, m)
        + (if Counts(last, candidate, w) then Value(last, m) else 0)
  }

  // REQ: BR-10 (percentage = achieved * 100 / target, NOT capped at 100)
  // Integer percentage, rounded down: it never shows 100 % before the goal
  // is really reached (team decision).
  function Percentage(achieved: nat, target: nat): nat
    requires target > 0     // REQ: US-14
  {
    achieved * 100 / target
  }

  // What the screen must show for one metric.
  // REQ: BR-11 (no goal for a type => raw volume only, no percentage)
  ghost function ExpectedLine(achieved: nat, goal: Option<nat>): Line
    requires ValidGoal(goal)
  {
    match goal
    case None => Line(achieved, None)
    case Some(t) => Line(achieved, Some(Percentage(achieved, t)))
  }

  // --------------------------------------------------------------------------
  // The verified method (UC-03, steps 2-4)
  // --------------------------------------------------------------------------

  method ComputeProgress(blocks: seq<Block>, candidate: nat, w: Week, goals: Goals)
    returns (r: Report)
    requires ValidWeek(w)                                             // REQ: BR-09
    requires ValidGoals(goals)                                        // REQ: US-14
    ensures r.time.achieved == Achieved(blocks, candidate, w, StudyTime)        // REQ: UC-03 step 2, BR-09, BR-12
    ensures r.questions.achieved == Achieved(blocks, candidate, w, Questions)   // REQ: UC-03 step 2, BR-09, BR-12
    ensures r.time.percentage.None? <==> goals.timeGoal.None?                   // REQ: BR-11
    ensures r.questions.percentage.None? <==> goals.questionsGoal.None?         // REQ: BR-11
    ensures r.time == ExpectedLine(r.time.achieved, goals.timeGoal)             // REQ: BR-10, BR-11
    ensures r.questions == ExpectedLine(r.questions.achieved, goals.questionsGoal) // REQ: BR-10, BR-11
  {
    var timeAcc: nat := 0;
    var qAcc: nat := 0;
    var i := 0;
    while i < |blocks|
      invariant 0 <= i <= |blocks|
      invariant timeAcc == Achieved(blocks[..i], candidate, w, StudyTime)
      invariant qAcc == Achieved(blocks[..i], candidate, w, Questions)
    {
      assert blocks[..i + 1][..i] == blocks[..i];
      var b := blocks[i];
      if b.owner == candidate && w.start <= b.start && b.start < w.end {
        timeAcc := timeAcc + b.duration;
        qAcc := qAcc + b.questions;
      }
      i := i + 1;
    }
    assert blocks[..|blocks|] == blocks;

    var tPct: Option<nat> := None;
    if goals.timeGoal.Some? {
      tPct := Some(timeAcc * 100 / goals.timeGoal.value);
    }
    var qPct: Option<nat> := None;
    if goals.questionsGoal.Some? {
      qPct := Some(qAcc * 100 / goals.questionsGoal.value);
    }
    r := Report(Line(timeAcc, tPct), Line(qAcc, qPct));
  }

  // --------------------------------------------------------------------------
  // Lemmas: properties that follow from the contract
  // --------------------------------------------------------------------------

  // Sum over a concatenation is the sum of the parts.
  lemma AchievedAppend(a: seq<Block>, b: seq<Block>, c: nat, w: Week, m: Metric)
    ensures Achieved(a + b, c, w, m) == Achieved(a, c, w, m) + Achieved(b, c, w, m)
    decreases |b|
  {
    if |b| == 0 {
      assert a + b == a;
    } else {
      var b' := b[..|b| - 1];
      assert (a + b)[..|a + b| - 1] == a + b';
      AchievedAppend(a, b', c, w, m);
    }
  }

  // A block that does not count contributes nothing, wherever it is inserted.
  lemma IrrelevantBlock(pre: seq<Block>, x: Block, post: seq<Block>, c: nat, w: Week, m: Metric)
    requires !Counts(x, c, w)
    ensures Achieved(pre + [x] + post, c, w, m) == Achieved(pre + post, c, w, m)
  {
    AchievedAppend(pre + [x], post, c, w, m);
    AchievedAppend(pre, [x], c, w, m);
    AchievedAppend(pre, post, c, w, m);
    assert ([x])[..0] == [];
  }

  // The "Sunday block" BDD scenario, now proven: a block that starts outside
  // the half-open week (e.g. at the next Monday 00:00) never changes the result.
  // REQ: BR-09
  lemma BlockOutsideWeekIgnored(pre: seq<Block>, x: Block, post: seq<Block>, c: nat, w: Week, m: Metric)
    requires x.start < w.start || x.start >= w.end
    ensures Achieved(pre + [x] + post, c, w, m) == Achieved(pre + post, c, w, m)
  {
    IrrelevantBlock(pre, x, post, c, w, m);
  }

  // Data from other candidates never changes the result.
  // REQ: BR-12
  lemma OtherCandidateIgnored(pre: seq<Block>, x: Block, post: seq<Block>, c: nat, w: Week, m: Metric)
    requires x.owner != c
    ensures Achieved(pre + [x] + post, c, w, m) == Achieved(pre + post, c, w, m)
  {
    IrrelevantBlock(pre, x, post, c, w, m);
  }

  // Keep only the candidate's own blocks.
  function Mine(blocks: seq<Block>, c: nat): seq<Block>
  {
    if |blocks| == 0 then []
    else
      var last := blocks[|blocks| - 1];
      Mine(blocks[..|blocks| - 1], c) + (if last.owner == c then [last] else [])
  }

  // Stronger form of BR-12: the result is a function of the candidate's own
  // blocks only. Two databases that agree on this candidate's blocks give the
  // same progress, whatever the other candidates did.
  // REQ: BR-12
  lemma OnlyOwnDataMatters(blocks: seq<Block>, c: nat, w: Week, m: Metric)
    ensures Achieved(blocks, c, w, m) == Achieved(Mine(blocks, c), c, w, m)
  {
    if |blocks| > 0 {
      var init := blocks[..|blocks| - 1];
      var last := blocks[|blocks| - 1];
      OnlyOwnDataMatters(init, c, w, m);
      AchievedAppend(Mine(init, c), if last.owner == c then [last] else [], c, w, m);
      assert ([last])[..0] == [];
    }
  }

  // REQ: BR-10. The percentage is not capped. It reaches 100 exactly when the goal
  // is reached, and grows past 100 in proportion to the excess.
  lemma PercentageNotCapped(achieved: nat, target: nat)
    requires target > 0
    ensures Percentage(achieved, target) >= 100 <==> achieved >= target
    ensures achieved >= 2 * target ==> Percentage(achieved, target) >= 200
    ensures achieved > target ==> Percentage(achieved, target) >= 100
  {
    var p := Percentage(achieved, target);
    assert p * target <= achieved * 100 < (p + 1) * target;
    if achieved >= target {
      assert achieved * 100 >= 100 * target;
    }
    if achieved >= 2 * target {
      assert achieved * 100 >= 200 * target;
    }
  }

  // Adding a counting block never decreases the result (progress is monotone).
  lemma AddingOwnBlockNeverDecreases(blocks: seq<Block>, x: Block, c: nat, w: Week, m: Metric)
    ensures Achieved(blocks + [x], c, w, m) >= Achieved(blocks, c, w, m)
  {
    assert (blocks + [x])[..|blocks|] == blocks;
  }

  // --------------------------------------------------------------------------
  // Concrete checks mirroring the UC-03 BDD scenarios (checked statically).
  // --------------------------------------------------------------------------

  method ScenarioChecks()
  {
    // Week: Monday 00:00 = 0, next Monday 00:00 = 604800 (a normal week).
    var w := Week(0, 604800);
    var b1 := Block(1, 3600, 5400, 20);       // candidate 1, inside the week
    var b2 := Block(1, 604799, 1800, 10);     // Sunday 23:59:59, inside
    var b3 := Block(1, 604800, 3600, 30);     // next Monday 00:00, outside
    var b4 := Block(2, 7200, 9999, 99);       // another candidate
    var blocks := [b1, b2, b3, b4];

    var r := ComputeProgress(blocks, 1, w, Goals(Some(3600), None));
    // Unfold the recursive sum one block at a time for the verifier.
    assert blocks[..3] == [b1, b2, b3] && blocks[..2] == [b1, b2] && blocks[..1] == [b1];
    assert [b1][..0] == [] && [b1, b2][..1] == [b1] && [b1, b2, b3][..2] == [b1, b2];
    assert Achieved([], 1, w, StudyTime) == 0;
    assert Achieved([b1], 1, w, StudyTime) == 5400;
    assert Achieved([b1, b2], 1, w, StudyTime) == 7200;
    assert Achieved([b1, b2, b3], 1, w, StudyTime) == 7200;
    assert Achieved(blocks, 1, w, StudyTime) == 7200;
    assert Achieved([b1], 1, w, Questions) == 20;
    assert Achieved([b1, b2], 1, w, Questions) == 30;
    assert Achieved([b1, b2, b3], 1, w, Questions) == 30;
    assert Achieved(blocks, 1, w, Questions) == 30;
    assert r.time.achieved == 7200;           // b3 and b4 ignored
    assert r.time.percentage == Some(200);    // BR-10: 200 %, not 100 %
    assert r.questions.achieved == 30;
    assert r.questions.percentage == None;    // BR-11: no questions goal
  }
}
