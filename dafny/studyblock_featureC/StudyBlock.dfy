module StudyBlockLifecycle {

  datatype BlockState = Running | Saved | Discarded

  datatype StudyRecord = StudyRecord(
    blockId: int,
    specialty: string,
    category: string,
    startTime: int,
    duration: int,
    hasQuestions: bool,
    questionCount: int
  )

  datatype StudyBlock = StudyBlock(
    id: int,
    specialty: string,
    category: string,
    startTime: int,
    lastActive: int,
    duration: int,
    state: BlockState
  )

  ghost predicate ValidRecord(r: StudyRecord) {
    |r.specialty| > 0 &&
    |r.category| > 0 &&
    r.duration >= 0 &&
    r.questionCount >= 0 &&
    (!r.hasQuestions ==> r.questionCount == 0)
  }

  ghost predicate ValidBlock(b: StudyBlock) {
    |b.specialty| > 0 &&
    |b.category| > 0 &&
    b.lastActive >= b.startTime &&
    b.duration >= 0
  }

  ghost predicate ValidLog(log: map<int, StudyRecord>) {
    forall id :: id in log ==> log[id].blockId == id && ValidRecord(log[id])
  }
  
    method StartBlock(id: int, specialty: string, category: string, startTime: int)
    returns (b: StudyBlock)
    requires |specialty| > 0 // REQ UC-01 ext 3a
    requires |category| > 0  // REQ UC-01
    ensures ValidBlock(b)
    ensures b.id == id && b.specialty == specialty && b.category == category
    ensures b.startTime == startTime && b.lastActive == startTime // REQ BR-01
    ensures b.duration == 0 && b.state == Running
  {
    b := StudyBlock(id, specialty, category, startTime, startTime, 0, Running);
  }

  method StopAndSave(b: StudyBlock, stopTime: int, log: map<int, StudyRecord>)
    returns (b': StudyBlock, log': map<int, StudyRecord>)
    requires ValidBlock(b) && ValidLog(log)
    requires b.state == Running
    requires stopTime >= b.startTime // REQ BR-01
    requires b.id !in log // REQ BR-02
    ensures ValidBlock(b') && ValidLog(log')
    ensures b'.state == Saved
    ensures b'.duration == stopTime - b.startTime // REQ BR-01
    ensures b.id in log'
    ensures log'[b.id] == StudyRecord(b.id, b.specialty, b.category, b.startTime, stopTime - b.startTime, false, 0) // REQ BR-01, BR-02
    ensures forall k :: k in log ==> k in log' && log'[k] == log[k]
    ensures |log'| == |log| + 1
  {
    var d := stopTime - b.startTime;
    var rec := StudyRecord(b.id, b.specialty, b.category, b.startTime, d, false, 0);
    b' := b.(duration := d, state := Saved);
    log' := log[b.id := rec];
  }

  method AttachQuestions(blockId: int, count: int, log: map<int, StudyRecord>)
    returns (log': map<int, StudyRecord>)
    requires ValidLog(log)
    requires blockId in log
    requires !log[blockId].hasQuestions // REQ UC-01
    requires count >= 0 // REQ BR-05, UC-01 ext 7b
    ensures ValidLog(log')
    ensures |log'| == |log|
    ensures blockId in log'
    ensures log'[blockId] == log[blockId].(hasQuestions := true, questionCount := count) // REQ BR-05
    ensures forall k :: k in log && k != blockId ==> k in log' && log'[k] == log[k]
  {
    var updated := log[blockId].(hasQuestions := true, questionCount := count);
    log' := log[blockId := updated];
  }

  // Uses lastActive - startTime, not now - startTime
  method Interrupt(
    b: StudyBlock,
    lastActive: int,
    now: int,
    minPartialTime: int,
    userWantsSave: bool,
    log: map<int, StudyRecord>
  )
    returns (b': StudyBlock, log': map<int, StudyRecord>)
    requires ValidBlock(b) && ValidLog(log)
    requires b.state == Running
    requires b.startTime <= lastActive <= now // REQ BR-03
    requires minPartialTime > 0 // REQ BR-04
    requires b.id !in log // REQ BR-02
    ensures ValidBlock(b') && ValidLog(log')
    ensures (lastActive - b.startTime < minPartialTime) ==>
      (b'.state == Discarded && log' == log) // REQ BR-04, UC-01 ext 4a
    ensures (lastActive - b.startTime >= minPartialTime && !userWantsSave) ==>
      (b'.state == Discarded && log' == log) // REQ UC-01 ext 4a
    ensures (lastActive - b.startTime >= minPartialTime && userWantsSave) ==>
      (b'.state == Saved &&
       b'.duration == lastActive - b.startTime &&
       b.id in log' &&
       log'[b.id] == StudyRecord(b.id, b.specialty, b.category, b.startTime, lastActive - b.startTime, false, 0) &&
       (forall k :: k in log ==> k in log' && log'[k] == log[k]) &&
       |log'| == |log| + 1) // REQ BR-03, BR-04, UC-01 ext 4a
  {
    var partial := lastActive - b.startTime;
    if partial < minPartialTime || !userWantsSave {
      b' := b.(lastActive := lastActive, duration := 0, state := Discarded);
      log' := log;
    } else {
      var rec := StudyRecord(b.id, b.specialty, b.category, b.startTime, partial, false, 0);
      b' := b.(lastActive := lastActive, duration := partial, state := Saved);
      log' := log[b.id := rec];
    }
  }

  method RetrySave(b: StudyBlock, log: map<int, StudyRecord>)
    returns (b': StudyBlock, log': map<int, StudyRecord>)
    requires ValidBlock(b) && ValidLog(log)
    requires b.state == Running || b.state == Saved
    requires b.state == Saved ==> b.id in log
    ensures ValidBlock(b') && ValidLog(log')
    ensures b'.state == Saved && b.id in log'
    ensures (b.id in log) ==> (log' == log && |log'| == |log|) // REQ BR-02, UC-01 ext 6a
    ensures (b.id !in log) ==>
      (log'[b.id] == StudyRecord(b.id, b.specialty, b.category, b.startTime, b.duration, false, 0) &&
       (forall k :: k in log ==> k in log' && log'[k] == log[k]) &&
       |log'| == |log| + 1) // REQ BR-02
  {
    if b.id in log {
      b' := b.(state := Saved);
      log' := log;
    } else {
      var rec := StudyRecord(b.id, b.specialty, b.category, b.startTime, b.duration, false, 0);
      b' := b.(state := Saved);
      log' := log[b.id := rec];
    }
  }
}