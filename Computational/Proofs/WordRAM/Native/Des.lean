/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.DesList  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesTag  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.BitsRd  -- proof-setup: allow-public-import

/-!
# Native deserializer: the full recursion over layouts (NativeDes)

**Not trusted.**

`ndes w enc hw L hL : NDesI w enc L` assembles the native deserializer of an arbitrary layout `L`
from the leaf nodes (`DesI`), products/options/sums (`DesComb`), lists (`DesList`) and tag chains
(`DesTag`). The side conditions are collected in `LayW w L`: every `natFix k` has `k ≤ w` and every
tag chain has depth `< 2 ^ w`. The reader leaf contracts `RdAll w` are discharged by
`Native/BitsRd.lean` (`rdAll`).
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram)
open ReductionDsl (Sig Ty)

namespace Computational.Proofs.WordRAM.Native.Des

open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay)
open Computational.Proofs.WordRAM.Native.DesI (NDesI RdAll ndesUnit ndesBool ndesNat ndesFix
  ndesBase)
open Computational.Proofs.WordRAM.Native.DesComb (ndesProd ndesOpt ndesSum)
open Computational.Proofs.WordRAM.Native.DesList (ndesList)
open Computational.Proofs.WordRAM.Native.DesTag (NTagI ntagOne ntagCons ndesTag)
open OracleComp OracleSpec

variable {S : Sig}

/-- The reader leaf contracts hold at every word size. -/
theorem rdAll (w : Nat) : RdAll w := fun _ _ _ _ _ =>
  ⟨BitsRd.rdNatOK, BitsRd.rdFixOK, BitsRd.rdBaseOK⟩

mutual

/-- **Well-formed layout** at word size `w`: fixed-width fields fit a word and tag chains are
shorter than `2 ^ w`. -/
@[expose] def LayW (w : Nat) : {t : Ty S} → Lay t → Prop
  | _, .unit => True
  | _, .bool => True
  | _, .nat => True
  | _, .natFix k => k ≤ w
  | _, .base _ _ => True
  | _, .opt L => LayW w L
  | _, .sum L M => LayW w L ∧ LayW w M
  | _, .prod L M => LayW w L ∧ LayW w M
  | _, .list L => LayW w L
  | _, .tag T => DesTag.TagLay.depth T < 2 ^ w ∧ TagW w T

/-- Well-formedness of every branch of a tag chain. -/
@[expose] def TagW (w : Nat) : {t : Ty S} → TagLay t → Prop
  | _, .one L => LayW w L
  | _, .cons L T => LayW w L ∧ TagW w T

end

variable (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)

mutual

/-- **The native deserializer of a well-formed layout.** -/
@[expose] def ndes (hw : 0 < w) : {t : Ty S} → (L : Lay t) → LayW w L → NDesI w enc L
  | _, .unit, _ => ndesUnit w enc
  | _, .bool, _ => ndesBool w enc hw (rdAll w)
  | _, .nat, _ => ndesNat w enc (rdAll w)
  | _, .natFix k, h => ndesFix w enc k h (rdAll w)
  | _, .base b fr, _ => ndesBase w enc b fr (rdAll w)
  | _, .opt L, h => ndesOpt (rdAll w) (ndes hw L h)
  | _, .sum L M, h => ndesSum (rdAll w) (ndes hw L h.1) (ndes hw M h.2)
  | _, .prod L M, h => ndesProd (ndes hw L h.1) (ndes hw M h.2)
  | _, .list L, h => ndesList (rdAll w) (ndes hw L h)
  | _, .tag T, h => ndesTag (rdAll w) (ntag hw T h.2) h.1

/-- **The native tag-chain walker of a well-formed chain.** -/
@[expose] def ntag (hw : 0 < w) : {t : Ty S} → (T : TagLay t) → TagW w T → NTagI w enc T
  | _, .one L, h => ntagOne (ndes hw L h)
  | _, .cons L T, h => ntagCons (ndes hw L h.1) (ntag hw T h.2)

end

end Computational.Proofs.WordRAM.Native.Des
