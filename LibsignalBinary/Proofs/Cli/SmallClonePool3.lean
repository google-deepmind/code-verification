/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.SmallClonePool2

/-! # Amortized Handshake `<session_structure::Chain as Clone>::clone` (`Cli.SmallClonePool3`) — COMDAT-twin transport of `SmallClonePool2` -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SmallClonePool3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails ptsToUninit
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RelocSite relocSiteAt
  relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt
  singleRelocRealizesWord codeAtomRealizesWords codeAtomRealizesSlice)
open VerifiedLibraries.RustStd (rustAllocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Cli.RatchetDefs (chainCloneAtom
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeChainCloneAtom hrm_ctx_chain_clone
  hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ProtoChainCloneBounded)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (rdlAllocAmortizedSpec)
open LibsignalBinary.Proofs.Cli.SmallClonePool2 (amortized_chain_clone_raw_ok)

@[expose] def amortizedProtoChainCloneSpec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 208 + allocStackNeed
    pre := fun rb =>
      ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
        ProtoChainCloneBounded ch ∧ amortizedProtoChainClonePhys ch ≤ physAvail ∧
        amortizedProtoChainCloneSlots ch ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
    post := fun _ _ =>
      ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
      heap (physAvail - amortizedProtoChainClonePhys ch) (slotsAvail - amortizedProtoChainCloneSlots ch) }

@[simp] theorem amortizedProtoChainCloneSpec_frameX16 (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (pa sa sn : Nat) :
    (amortizedProtoChainCloneSpec heap dstBlock srcBlock sretPtr srcPtr dq ch pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem amortizedProtoChainCloneSpec_frameX30 (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (pa sa sn : Nat) :
    (amortizedProtoChainCloneSpec heap dstBlock srcBlock sretPtr srcPtr dq ch pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## COMDAT-Twin Transport (`handshakeChainCloneAtom` → `chainCloneAtom`) -/

private def twinPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      if id == chainCloneAtom.id then pl.atomAddr handshakeChainCloneAtom.id else pl.atomAddr id
    veneerAt := fun id off =>
      if id == chainCloneAtom.id then pl.veneerAt handshakeChainCloneAtom.id off else pl.veneerAt id off }

private def isCallSym (r : RelocSite) : Bool :=
  r.kind == .call26 && match r.target with | .sym _ _ => true | _ => false

private theorem relax_none_of_callSym {a : CodeAtom} (hall : a.relocs.all isCallSym = true) (off : Nat) :
    relaxableAdrpAddAt a off = none ∧ relaxableGotPairAt a off = none ∧ relaxableTlsIePairAt a off = none := by
  have hk : ∀ r, relocSiteAt a.relocs off = some r → r.kind = .call26 := fun r hf => by
    have ha := List.all_eq_true.mp hall r (List.mem_of_find?_eq_some hf)
    simp only [isCallSym, Bool.and_eq_true, beq_iff_eq] at ha; exact ha.1
  refine ⟨?_, ?_, ?_⟩
  · unfold relaxableAdrpAddAt; cases hf : relocSiteAt a.relocs off with
    | none => rfl | some r => simp [hk r hf]
  · unfold relaxableGotPairAt; cases hf : relocSiteAt a.relocs off with
    | none => rfl | some r => simp [hk r hf]
  · unfold relaxableTlsIePairAt; cases hf : relocSiteAt a.relocs off with
    | none => rfl | some r => simp [hk r hf]

private theorem singleReloc_twin (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf : BitVec 32) {r : RelocSite} (hr : isCallSym r = true) :
    singleRelocRealizesWord handshakeChainCloneAtom.id pl pc off w0 wElf r =
      singleRelocRealizesWord chainCloneAtom.id (twinPl pl) pc off w0 wElf r := by
  simp only [isCallSym, Bool.and_eq_true, beq_iff_eq] at hr
  rcases hr with ⟨hk, ht⟩
  cases hrt : r.target with
  | atom _ _ => simp [hrt] at ht
  | sym s w =>
    unfold singleRelocRealizesWord; rw [hk, hrt]
    simp [twinPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
    rfl

private theorem twinWords_eq (pl : LinkPlacement) (base : BitVec 64)
    (hrel : handshakeChainCloneAtom.relocs = chainCloneAtom.relocs)
    (hall : chainCloneAtom.relocs.all isCallSym = true) :
    ∀ (n off : Nat) (r1 r2 : List (BitVec 8)),
      codeAtomRealizesWords handshakeChainCloneAtom pl base n off r1 r2 =
        codeAtomRealizesWords chainCloneAtom (twinPl pl) base n off r1 r2
  | 0, _, _, _ => rfl
  | 1, off, _, _ => by
    simp only [codeAtomRealizesWords, hrel]
    cases hf : relocSiteAt chainCloneAtom.relocs off with
    | none => rfl
    | some r => exact singleReloc_twin pl _ off _ _ (List.all_eq_true.mp hall r (List.mem_of_find?_eq_some hf))
  | k + 2, off, r1, r2 => by
    have h1 := relax_none_of_callSym (a := handshakeChainCloneAtom) (hrel.symm ▸ hall) off
    have h2 := relax_none_of_callSym (a := chainCloneAtom) hall off
    simp only [codeAtomRealizesWords, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, hrel]
    have hhead :
        (match relocSiteAt chainCloneAtom.relocs off with
         | none => Arm64.word32OfBytesLE r2 0 == Arm64.word32OfBytesLE r1 0
         | some r => singleRelocRealizesWord handshakeChainCloneAtom.id pl (base + BitVec.ofNat 64 off) off
             (Arm64.word32OfBytesLE r1 0) (Arm64.word32OfBytesLE r2 0) r) =
        (match relocSiteAt chainCloneAtom.relocs off with
         | none => Arm64.word32OfBytesLE r2 0 == Arm64.word32OfBytesLE r1 0
         | some r => singleRelocRealizesWord chainCloneAtom.id (twinPl pl) (base + BitVec.ofNat 64 off) off
             (Arm64.word32OfBytesLE r1 0) (Arm64.word32OfBytesLE r2 0) r) := by
      cases hf : relocSiteAt chainCloneAtom.relocs off with
      | none => rfl
      | some r => exact singleReloc_twin pl _ off _ _ (List.all_eq_true.mp hall r (List.mem_of_find?_eq_some hf))
    exact congr (congrArg (· && ·) hhead) (twinWords_eq pl base hrel hall (k + 1) (off + 4) (r1.drop 4) (r2.drop 4))

private theorem handshake_chain_clone_twin_loaded {pl : LinkPlacement} :
    CodeAtomLoaded handshakeChainCloneAtom pl ⊢ CodeAtomLoaded chainCloneAtom (twinPl pl) := by
  have hbytes : handshakeChainCloneAtom.bytes = chainCloneAtom.bytes := rfl
  have halign : handshakeChainCloneAtom.align = chainCloneAtom.align := rfl
  have hrel : handshakeChainCloneAtom.relocs = chainCloneAtom.relocs := by decide
  have hall : chainCloneAtom.relocs.all isCallSym = true := by decide
  have haddr : pl.atomAddr handshakeChainCloneAtom.id = (twinPl pl).atomAddr chainCloneAtom.id := by simp [twinPl]
  unfold CodeAtomLoaded; refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  have hreal' : codeAtomRealizesSlice chainCloneAtom (twinPl pl) slice = true := by
    unfold codeAtomRealizesSlice at hreal ⊢
    rw [← hbytes, ← halign, ← haddr]
    simpa [hrel, twinWords_eq pl (pl.atomAddr handshakeChainCloneAtom.id) hrel hall] using hreal
  rw [haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal' Entails.rfl)
    (sepExists_intro (fun s => ⌜codeAtomRealizesSlice chainCloneAtom (twinPl pl) s = true⌝ ∗
      Carbon.codeAt ((twinPl pl).atomAddr chainCloneAtom.id) s) slice)

theorem amortized_handshake_chain_clone_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hmono : ∀ {pa' pa0 sa' sa0 : Nat}, pa' ≤ pa0 → sa' ≤ sa0 → heap pa0 sa0 ⊢ heap pa' sa') (halloc_am : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocAmortizedSpec heap block pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx (amortizedProtoChainCloneSpec heap block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed) := by
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hmem := fun bs => hrm_memcpy_uninit_ok (onExit := onExit) dq bs hpl hctx
  have hraw := amortized_chain_clone_raw_ok (pl := twinPl pl) heap block allocStackNeed srcBlock
    sretPtr srcPtr dq ch physAvail slotsAvail
    (Entails.trans (hrm_ctx_chain_clone hctx) handshake_chain_clone_twin_loaded)
    (fun off => by simp [twinPl, hpl.no_veneers])
    hshim hmem hmono halloc_am
  have haddr : (twinPl pl).atomAddr chainCloneAtom.id = pl.atomAddr handshakeChainCloneAtom.id := by simp [twinPl]
  rw [haddr] at hraw
  exact hraw

end LibsignalBinary.Proofs.Cli.SmallClonePool3
