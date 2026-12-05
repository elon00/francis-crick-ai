import LeanVerify.Correctness
namespace LeanVerify
def francis_crick_aiInitReserve : ReserveState :=
  { initialized := true, authority := 7, totalSupply := 0, reserveLamports := 500 }
example : (francis_crick_aiDisburse francis_crick_aiInitReserve 7 200).isSome = true := by decide
example : francis_crick_aiDisburse francis_crick_aiInitReserve 9 200 = none := by decide
example : francis_crick_aiDisburse francis_crick_aiInitReserve 7 600 = none := by decide
end LeanVerify
