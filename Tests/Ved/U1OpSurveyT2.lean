import Tests.Ved.U1OpSurveyCases

/-! # `#ved_u1` by operation: part 2 of the pinned table (`Tests/Ved/U1OpSurvey.lean`) -/

namespace Tests.Ved.U1OpSurveyT2

open Lean Elab Command Term Tests.Ved.U1OpSurveyCases

/--
info: VED U1 SURVEY 2
c_and OK
r_and OK
c_or OK
r_or OK
c_xor OK
r_xor OK
c_xor1 OK
c_shl OK
r_shl OK
c_shr OK
r_shr OK
c_sshr OK
r_sshr OK
c_shlv OK
r_shlv OK
c_shrv OK
r_shrv OK
c_ashr OK
r_ashr OK
c_eq OK
r_eq OK
c_beq OK
c_ult OK
r_ult OK
-/
#guard_msgs in
run_cmd liftTermElabM do logInfo m!"VED U1 SURVEY 2\n{← tableOf (part 2)}"

end Tests.Ved.U1OpSurveyT2
