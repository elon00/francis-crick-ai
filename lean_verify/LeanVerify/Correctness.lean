import LeanVerify.Security
namespace LeanVerify
theorem francis_crick_ai_disburse_conserves_reserve (st st' : ReserveState) (caller amt : Nat)
    (hOk : francis_crick_aiDisburse st caller amt = some st') :
    st'.reserveLamports + amt = st.reserveLamports := by
  unfold francis_crick_aiDisburse at hOk
  split at hOk
  · contradiction
  · rename_i hCond
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq, not_or] at hCond
    have hLe : amt <= st.reserveLamports := Nat.le_of_not_lt hCond.2
    injection hOk with hEq
    subst hEq
    dsimp only
    omega
end LeanVerify
