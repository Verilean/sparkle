import Tests.Ved.U1OpSurveyCases

/-! # `#ved_u1` by operation: part 1 of the pinned table (`Tests/Ved/U1OpSurvey.lean`) -/

namespace Tests.Ved.U1OpSurveyT1

open Lean Elab Command Term Tests.Ved.U1OpSurveyCases

/--
info: VED U1 SURVEY 1
TABLE
-/
#guard_msgs in
run_cmd liftTermElabM do logInfo m!"VED U1 SURVEY 1\n{← tableOf (part 1)}"

end Tests.Ved.U1OpSurveyT1
