import LeanVerify.Invariants
namespace LeanVerify
theorem francis_crick_ai_curve_price_nonzero (supply : Nat) :
    francis_crick_aiCurvePrice supply > 0 := by
  unfold francis_crick_aiCurvePrice francis_crick_aiInitialPrice
  omega

theorem francis_crick_ai_unauthorized_disburse_rejected (st : ReserveState) (caller amt : Nat)
    (hAuth : caller != st.authority) : francis_crick_aiDisburse st caller amt = none := by
  simp [francis_crick_aiDisburse, hAuth]

theorem francis_crick_ai_over_reserve_disburse_rejected (st : ReserveState) (caller amt : Nat)
    (hOver : amt > st.reserveLamports) : francis_crick_aiDisburse st caller amt = none := by
  unfold francis_crick_aiDisburse
  have hCmp : decide (amt > st.reserveLamports) = true := decide_eq_true hOver
  rw [hCmp]
  simp
end LeanVerify
