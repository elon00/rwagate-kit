import LeanVerify.Invariants
namespace LeanVerify
theorem rwagate_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : rwagate_kitMint st amt val = none := by
  simp [rwagate_kitMint, hLock]

theorem rwagate_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * rwagate_kitUnitCostWei) : rwagate_kitMint st amt val = none := by
  unfold rwagate_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem rwagate_kit_zero_owner_rejected (st : ContractState) :
    rwagate_kitAcceptOwner st 0 = none := by
  simp [rwagate_kitAcceptOwner]
end LeanVerify
