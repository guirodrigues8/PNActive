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
  }
}