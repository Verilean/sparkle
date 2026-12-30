import Tests.Ved.U1OpSurveyCases

/-! # `#ved_u1` by operation: part 1 of the pinned table (`Tests/Ved/U1OpSurvey.lean`) -/

namespace Tests.Ved.U1OpSurveyT1

open Lean Elab Command Term Tests.Ved.U1OpSurveyCases

/--
info: VED U1 SURVEY 1
r_sub_sext proof:omega
c_add_zext OK
r_add_zext OK
c_sext_add proof:omega
r_sext_add proof:omega
c_add OK
r_add OK
c_add1 OK
r_add1 OK
c_sub OK
r_sub OK
c_mul OK
r_mul OK
c_mul16 OK
c_neg OK
r_neg OK
c_div synthesis
c_mod synthesis
c_not OK
r_not OK
c_and OK
r_and OK
c_or OK
-/
#guard_msgs in
run_cmd liftTermElabM do logInfo m!"VED U1 SURVEY 1\n{← tableOf (part 1)}"

end Tests.Ved.U1OpSurveyT1
