/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.RehashPure16
public import CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts
public import ProofLib.X86.Program.Tiers

/-!
# Shared V5 Helpers for `RawTable::reserve_rehash` (`ReserveRehash.Common`)

Shared certificate abbreviations, return-block lemmas (`46`/`47`), stack-alloca splitting helpers,
and bitvector utilities reused across the Path A (`rehash_in_place`) and Path B (`resize`) modules.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

public abbrev rrCert : X86AtomCert :=
  rINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1FCert

public abbrev rrFn : V4Fn := rrCert.toMidFn.fn


public theorem rrBlk46_47_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop} :
    PostB [.int .w64 0xffffffffffffffff#64] ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 46 [] := by
  prog_steps_block
  prog_steps_block
  exact X86.Entails.rfl

public theorem rrBlk47_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {v : BitVec 64} :
    PostB [.int .w64 v] ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 47 [.int .w64 v] := by
  prog_steps_block
  exact X86.Entails.rfl

public theorem rrAlloca24_split (a : BitVec 64) :
    X86.ptsToUninit a 24 =
      (X86.ptsToUninit a 8 ∗ X86.ptsToUninit (a + 8#64) 8 ∗ X86.ptsToUninit (a + 16#64) 8) := by
  rw [show (24 : Nat) = 8 + 16 from rfl, X86.ptsToUninit_add (by omega)]
  rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by omega)]
  simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]

public theorem rrAlloca8_split4 (a : BitVec 64) :
    X86.ptsToUninit a 8 = (X86.ptsToUninit a 4 ∗ X86.ptsToUninit (a + 4#64) 4) := by
  rw [show (8 : Nat) = 4 + 4 from rfl, X86.ptsToUninit_add (by omega)]

public theorem rrAlloca_to_uninit24 (a : BitVec 64) (v0 v8 v16 : BitVec 64) :
    X86.ptsTo a .full (AsmCore.leBytes64 v0) ∗
    X86.ptsTo (a + 8#64) .full (AsmCore.leBytes64 v8) ∗
    X86.ptsTo (a + 16#64) .full (AsmCore.leBytes64 v16) ⊢
      |==> X86.ptsToUninit a 24 := by
  rw [rrAlloca24_split]
  have h0 : X86.ptsTo a .full (AsmCore.leBytes64 v0) ⊢ |==> X86.ptsToUninit a 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit a (AsmCore.leBytes64 v0)
  have h8 : X86.ptsTo (a + 8#64) .full (AsmCore.leBytes64 v8) ⊢ |==> X86.ptsToUninit (a + 8#64) 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (a + 8#64) (AsmCore.leBytes64 v8)
  have h16 : X86.ptsTo (a + 16#64) .full (AsmCore.leBytes64 v16) ⊢ |==> X86.ptsToUninit (a + 16#64) 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (a + 16#64) (AsmCore.leBytes64 v16)
  refine X86.Entails.trans (X86.sepConj_mono h0 (X86.sepConj_mono h8 h16)) ?_
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_sepConj _ _)) (X86.bupd_sepConj _ _)


public theorem sle_zero_iff_not_getLsbD7 (b : BitVec 8) : (0#8).sle b = !(b.getLsbD 7) := by
  revert b; decide


end CaseStudies.Hashbrown.X86
