import LeanVerify.Transitions
namespace LeanVerify
def rwagate_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= rwagate_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
