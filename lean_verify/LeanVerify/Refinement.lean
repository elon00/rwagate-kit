import LeanVerify.Correctness
namespace LeanVerify
def rwagate_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (rwagate_kitMint rwagate_kitInit 2 (2 * rwagate_kitUnitCostWei)).isSome = true := by decide
example : rwagate_kitMint { rwagate_kitInit with locked := 2 } 1 rwagate_kitUnitCostWei = none := by decide
example : rwagate_kitAcceptOwner rwagate_kitInit 0 = none := by decide
end LeanVerify
