import LeanVerify.Transitions
namespace LeanVerify
def francis_crick_aiCurvePrice (supply : Nat) : Nat :=
  francis_crick_aiInitialPrice + francis_crick_aiSlope * supply
end LeanVerify
