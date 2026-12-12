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

}