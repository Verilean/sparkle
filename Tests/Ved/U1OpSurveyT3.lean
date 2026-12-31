import Tests.Ved.U1OpSurveyCases

/-! # `#ved_u1` by operation: part 3 of the pinned table (`Tests/Ved/U1OpSurvey.lean`) -/

namespace Tests.Ved.U1OpSurveyT3

open Lean Elab Command Term Tests.Ved.U1OpSurveyCases

/--
info: VED U1 SURVEY 3
c_ule OK
r_ule OK
c_slt OK
r_slt OK
c_sle OK
r_sle OK
c_sle8 OK
c_lt OK
r_lt OK
c_le OK
r_le OK
c_band OK
r_band OK
c_bor OK
c_bxor OK
c_bnot OK
r_bnot OK
c_mux OK
r_mux OK
r_delay OK
r_delay1 OK
r_delayb OK
-/
#guard_msgs in
run_cmd liftTermElabM do logInfo m!"VED U1 SURVEY 3\n{← tableOf (part 3)}"

end Tests.Ved.U1OpSurveyT3
