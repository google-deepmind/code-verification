/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfHmacFin -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfUpdateBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.KdfExpandPure
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5HkdfToSliceDecomp
import LibsignalBinary.Proofs.Common.V5Kit
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `kdf::hkdf_to_slice` ProofLib V5 Proof (`KdfExpand`)

Proves the end-to-end `0-sorry` contract `hkdf_to_slice_atom_ok` (`hkdfToSliceSpec`) for
`spqr::kdf::hkdf_to_slice` (`hkdfToSliceAtom`) via `ProofLib.Arm64.V5`
(`GeneratedLean.VDec.SpqrV5HkdfToSliceDecomp`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfExpand

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec SepProp SepPersistent Dfrac Entails
  bupd_mono bupd_frame_r bupd_intro
  ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_sepConj_left sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.HMAC (ShaState sha256IV chunks64 hmacWith)
open CryptoVerification.LibsignalSpqrV1 (
  hkdfMaxOkmLen hkdfExtractBytes hkdfToSliceUnchecked length_hmacWith
)
open LibsignalBinary.Proofs.Spqr.Defs (extMemcpySym extSha256CompressSym)
open LibsignalBinary.Proofs.Spqr.KdfPure (
  shaStateBytes length_shaStateBytes sha256CompressSpec
  hmacIpad hmacOpad length_hmacIpad
  HmacSha256Bytes length_hmacSha256Bytes HmacSha256Own
  chunks64_of_lt foldl_chunks64_append_of_dvd foldl_chunks64_single
)
open LibsignalBinary.Proofs.Spqr.KdfExpandPure (
  hkdfBlockAt length_hkdfBlockAt hkdfExpandTail
  hkdfToSliceUnchecked_eq_expandTail okmLen_add_neg8161_ge okmLen_zero_add_neg8161_lt
)
open LibsignalBinary.Proofs.Spqr.KdfHmacFin (hmacFinalizeFixedAtom hmacFinalizeFixedSpec)
open LibsignalBinary.Proofs.Spqr.KdfHmacInit (
  hmacNewFromSliceAtom hmacNewFromSliceSpec lsr6_of_lt61 and_mask64_of_lt61 and_63_of_lt64
)
open LibsignalBinary.Proofs.Spqr.KdfUpdateBase (hkdfToSliceAtom hkdfToSliceSpec)
open ProofLib.V4 (AllocaId BlockId CallConvId SymId Val V4Block V4CallSpec V4Fn)
open ProofLib.Arm64.V4 (
  Arm64AtomHints Arm64EnvCtx Arm64AbiLowerSoundTermNoTpidrWith AtomLiveVeneersLoaded
  FrameChunksAbLayout arm64V4Arch
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
  atomLiveVeneersLoaded_of_relocs checkArm64Atom fnUsesTlsBase
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidBlockCtx MidFn MidProg wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  arm64ExtSound_empty arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty abiCallOk_of_wpProgCall_gpr
)
open GeneratedLean.VDec.SpqrV5HkdfToSliceDecomp (
  spqrHkdfToSlice_cc spqrHkdfToSlice_ccTable spqrHkdfToSlice_hints spqrHkdfToSlice_l1
  spqrHkdfToSlice_atom_ok
)
open LibsignalBinary.Proofs.Common.V5Kit (
  markDeadHints markDeadFn checkArm64Atom_markDead fnUsesTlsBase_markDead
)

/-! ## 1. Dead-Block Hints, L1/L2 Definitions, & Lowering Certificate -/

private def deadBlockIds : List Nat := [37, 38, 39]

private def hkdfHintsDead : Arm64AtomHints :=
  markDeadHints spqrHkdfToSlice_hints deadBlockIds

private def hkdfL1Dead : V4Fn :=
  markDeadFn spqrHkdfToSlice_l1 deadBlockIds

private theorem hkdfL1Dead_atom_ok :
    checkArm64Atom hkdfToSliceAtom spqrHkdfToSlice_ccTable hkdfHintsDead hkdfL1Dead = true :=
  checkArm64Atom_markDead hkdfToSliceAtom spqrHkdfToSlice_ccTable
    spqrHkdfToSlice_hints spqrHkdfToSlice_l1 deadBlockIds (by decide) spqrHkdfToSlice_atom_ok

private theorem hkdfL1Dead_noTls : fnUsesTlsBase hkdfL1Dead = false :=
  fnUsesTlsBase_markDead spqrHkdfToSlice_l1 deadBlockIds (by decide +kernel)

private def liveCallOffs : List Nat :=
  [0x44, 0xb8, 0xdc, 0xf8, 0x12c, 0x140, 0x178, 0x188,
   0x304, 0x354, 0x370, 0x3a0, 0x3b4, 0x3ec, 0x408, 0x444,
   0x454, 0x494, 0x4b0, 0x4fc, 0x50c, 0x5e8, 0x604, 0x630,
   0x648, 0x670, 0x690, 0x6ac, 0x6d8]

private theorem hkdfLiveOffs_ok :
    hkdfToSliceAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hkdfHintsDead.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then liveCallOffs.contains r.offset
        else true
      else true) = true := by
  decide +kernel

private theorem hkdfLiveVeneers_of_none {pl : LinkPlacement}
    (hnone : ∀ off ∈ liveCallOffs, pl.veneerAt hkdfToSliceAtom.id off = none) :
    AtomSep.emp ⊢ AtomLiveVeneersLoaded hkdfToSliceAtom hkdfHintsDead pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hall := List.all_eq_true.mp hkdfLiveOffs_ok r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hk, ↓reduceIte] at hall
  have hliveB : hkdfHintsDead.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    obtain ⟨b, hb, hnd, hlo, hhi⟩ := hlive
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hliveB, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hall
  exact hnone r.offset hall

/-! ## 2. External Callee Environment & `MidProg` Linking -/

private abbrev hkdfEntrySym : SymId := 100

private def hkdfSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr hmacNewFromSliceAtom.id
  | 1 => pl.symAddr extMemcpySym
  | 2 => pl.symAddr extSha256CompressSym
  | 3 => pl.atomAddr hmacFinalizeFixedAtom.id
  | 100 => pl.atomAddr hkdfToSliceAtom.id
  | sym =>
      match spqrHkdfToSlice_hints.callees.find? (·.sym == sym) with
      | some d => pl.resolveTarget d.target d.addend
      | none =>
          match spqrHkdfToSlice_hints.syms.find? (·.sym == sym) with
          | some d => pl.resolveTarget d.target d.addend
          | none => 0#64

private def hkdfStackOf (csn : Nat) : SymId → Nat
  | 0 | 1 | 2 | 3 => 544 + csn
  | 100 => 688 + (544 + csn)
  | _ => 0

private abbrev HmacNewArg := BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8)
private abbrev MemcpyArg := Dfrac × List (BitVec 8) × Nat
private abbrev ShaCompArg := BitVec 64 × BitVec 64 × Dfrac × ShaState × List (BitVec 8)
private abbrev HmacFinArg :=
  BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8)

private abbrev hmacNewPre (shaInv : SepProp) (a : HmacNewArg) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, x2] =>
    let (sret, keyPtr, dqK, key) := a
    ⌜x0 = sret ∧ x1 = keyPtr ∧ x2 = BitVec.ofNat 64 key.length ∧
      sret.toNat % 8 = 0 ∧ sret.toNat + 152 ≤ 2 ^ 64 ∧
      keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 61⌝ ∗
    shaInv ∗ ptsToUninit sret 152 ∗ ptsTo keyPtr dqK key
  | _ => ⌜False⌝

private abbrev hmacNewPost (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (a : HmacNewArg) (_ _ : List (BitVec 64)) : SepProp :=
  let (sret, keyPtr, dqK, key) := a
  shaInv ∗ ptsToU64 sret .full 0#64 ∗
    HmacSha256Own (sret + 8#64) .full []
      (F sha256IV (hmacIpad F key)) 1 (F sha256IV (hmacOpad F key)) ∗
    ptsTo keyPtr dqK key

private abbrev memcpyPre (a : MemcpyArg) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, x2] =>
    let (dq, srcBs, n) := a
    ⌜x2 = BitVec.ofNat 64 n ∧ srcBs.length = n ∧ n < 2 ^ 64 ∧
      x0.toNat + n ≤ 2 ^ 64 ∧ x1.toNat + n ≤ 2 ^ 64⌝ ∗
    ptsToUninit x0 n ∗ ptsTo x1 dq srcBs
  | _ => ⌜False⌝

private abbrev memcpyPost (a : MemcpyArg) (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [x0, x1, _], [_] =>
    let (dq, srcBs, _) := a
    ptsTo x0 .full srcBs ∗ ptsTo x1 dq srcBs
  | _, _ => ⌜False⌝

private abbrev shaCompPre (shaInv : SepProp) (a : ShaCompArg) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, x2] =>
    let (stPtr, blkPtr, dqBlk, st, bs) := a
    ⌜x0 = stPtr ∧ stPtr.toNat % 4 = 0 ∧ stPtr.toNat + 32 ≤ 2 ^ 64 ∧
      x1 = blkPtr ∧ bs.length = 64 * x2.toNat ∧ 1 ≤ x2.toNat ∧
      blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    shaInv ∗ ptsTo stPtr .full (shaStateBytes st) ∗ ptsTo blkPtr dqBlk bs
  | _ => ⌜False⌝

private abbrev shaCompPost (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (a : ShaCompArg) (_ _ : List (BitVec 64)) : SepProp :=
  let (stPtr, blkPtr, dqBlk, st, bs) := a
  shaInv ∗ ptsTo stPtr .full (shaStateBytes ((chunks64 bs).foldl F st)) ∗ ptsTo blkPtr dqBlk bs

private abbrev hmacFinPre (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (a : HmacFinArg) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1] =>
    let (outPtr, hmacPtr, key, proc, pend, tail) := a
    ⌜x0 = outPtr ∧ x1 = hmacPtr ∧ outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      hmacPtr.toNat % 8 = 0 ∧ hmacPtr.toNat + 144 ≤ 2 ^ 64 ∧
      proc.length % 64 = 0 ∧ pend.length ≤ 63 ∧ pend.length + tail.length = 63 ∧
      1 + proc.length / 64 < 2 ^ 55⌝ ∗
    shaInv ∗ ptsToUninit outPtr 32 ∗
      ptsTo hmacPtr .full (HmacSha256Bytes pend tail
        ((chunks64 (hmacIpad F key ++ proc)).foldl F sha256IV)
        (1 + proc.length / 64) (F sha256IV (hmacOpad F key)))
  | _ => ⌜False⌝

private abbrev hmacFinPost (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (a : HmacFinArg) (_ _ : List (BitVec 64)) : SepProp :=
  let (outPtr, hmacPtr, key, proc, pend, _) := a
  shaInv ∗ ptsTo outPtr .full (hmacWith F key (proc ++ pend)) ∗ ptsToUninit hmacPtr 144

private def hkdfExt (pl : LinkPlacement) (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (hkdfSymAddr pl) spqrHkdfToSlice_ccTable)
    |>.withCallFam 0 1 (fun a : HmacNewArg => mkV4GprSpec 1 3 1 (hmacNewPre shaInv a) (hmacNewPost F shaInv a)))
    |>.withCallFam 1 1 (fun a : MemcpyArg => mkV4GprSpec 1 3 1 (memcpyPre a) (memcpyPost a)))
    |>.withCallFam 2 2 (fun a : ShaCompArg => mkV4GprSpec 2 3 0 (shaCompPre shaInv a) (shaCompPost F shaInv a)))
    |>.withCallFam 3 3 (fun a : HmacFinArg => mkV4GprSpec 3 2 1 (hmacFinPre F shaInv a) (hmacFinPost F shaInv a))

private def hkdfProg : MidProg :=
  MidProg.add MidProg.empty hkdfEntrySym
    { fn := hkdfL1Dead
      cc := 0
      abPred := FrameChunksAbLayout hkdfHintsDead.frameSize hkdfHintsDead.chunks }

private theorem hkdfExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp) (csn : Nat)
    (hnew : ∀ (sret keyPtr : BitVec 64) (dqK : Dfrac) (key : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr hmacNewFromSliceAtom.id) ctx
        (hmacNewFromSliceSpec F shaInv sret keyPtr dqK key csn))
    (hfin : ∀ (outPtr hmacPtr : BitVec 64) (key proc pend : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr hmacFinalizeFixedAtom.id) ctx
        (hmacFinalizeFixedSpec F shaInv outPtr hmacPtr key proc pend csn))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (hcomp : ∀ (stPtr blkPtr : BitVec 64) (dq : Dfrac) (st : ShaState) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extSha256CompressSym) ctx
        (sha256CompressSpec F shaInv stPtr blkPtr dq st bs csn)) :
    Arm64ExtSound onExit ctx (hkdfExt pl F shaInv) (hkdfStackOf csn) .sysv := by
  unfold hkdfExt
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun (a : HmacFinArg) => hmacFinalizeFixedSpec F shaInv a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 csn)
    (arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun (a : ShaCompArg) => sha256CompressSpec F shaInv a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 csn)
      (arm64ExtSound_withCallFam_abiCallOk_gpr
        (abiSpec := fun (a : MemcpyArg) => memcpyUninitSpec a.1 a.2.1)
        (arm64ExtSound_withCallFam_abiCallOk_gpr
          (abiSpec := fun (a : HmacNewArg) => hmacNewFromSliceSpec F shaInv a.1 a.2.1 a.2.2.1 a.2.2.2 csn)
          (arm64ExtSound_empty (hkdfSymAddr pl) spqrHkdfToSlice_ccTable (hkdfStackOf csn))
          rfl (fun _ => by simp only [hmacNewFromSliceSpec, hkdfStackOf]; omega)
          (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
          (fun a => hnew a.1 a.2.1 a.2.2.1 a.2.2.2))
        rfl (fun _ => by simp only [memcpyUninitSpec, hkdfStackOf]; omega)
        (fun a _ => by
          rcases a with ⟨dq, srcBs, n⟩
          dsimp only [memcpyPre, memcpyUninitSpec]
          refine AtomSep.pure_sepConj_elim_left fun ⟨hx2, hlen, hn, h0, h1⟩ => ?_
          have htn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
          rw [hx2, htn]
          exact pure_sepConj_intro_left ⟨hlen, h0, h1⟩ Entails.rfl)
        (fun a r0 r1 => by
          simp only [memcpyUninitSpec, memcpyPost, ProofLib.Arm64.V5.aapcs64GprVals]
          exact Entails.trans
            (Q := ⌜r1.x0 = r0.x0⌝ ∗ (ptsTo r0.x0 .full a.2.1 ∗ ptsTo r0.x1 a.1 a.2.1))
            (by sep_perm) (AtomSep.pure_sepConj_elim_left fun _ => Entails.rfl))
        (fun a => hmemcpy a.1 a.2.1))
      rfl (fun _ => by simp only [sha256CompressSpec, hkdfStackOf]; omega)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun a => hcomp a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2))
    rfl (fun _ => by simp only [hmacFinalizeFixedSpec, hkdfStackOf]; omega)
    (fun a _ => by
      rcases a with ⟨outPtr, hmacPtr, key, proc, pend, tail⟩
      dsimp only [hmacFinPre, hmacFinalizeFixedSpec]
      refine AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, ho, hal, hb, hpr, hpe, hpt, hcn⟩ => ?_
      refine pure_sepConj_intro_left ⟨h0, h1, ho, hpr, hpe, hcn⟩ ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      unfold HmacSha256Own
      exact Entails.trans (pure_sepConj_intro_left ⟨hal, hb, hpe, by omega, hcn⟩ Entails.rfl)
        (sepExists_intro (fun t => ⌜hmacPtr.toNat % 8 = 0 ∧ hmacPtr.toNat + 144 ≤ 2 ^ 64 ∧ pend.length ≤ 63 ∧
          t.length = 63 - pend.length ∧ 1 + proc.length / 64 < 2 ^ 55⌝ ∗
          ptsTo hmacPtr .full (HmacSha256Bytes pend t ((chunks64 (hmacIpad F key ++ proc)).foldl F sha256IV)
            (1 + proc.length / 64) (F sha256IV (hmacOpad F key)))) tail))
    (fun _ _ _ => Entails.rfl)
    (fun a => hfin a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1)

private theorem hkdf_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (csn : Nat) (envCtx : Arm64EnvCtx)
    (hSym : envCtx.symAddr = hkdfSymAddr pl)
    (hcode : ctx ⊢ CodeAtomLoaded hkdfToSliceAtom pl)
    (hven : AtomSep.emp ⊢ AtomLiveVeneersLoaded hkdfToSliceAtom hkdfHintsDead pl)
    (hCalls : ∀ (s : SymId) (cId : CallConvId) (c : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (sp : V4CallSpec SepProp),
      spqrHkdfToSlice_ccTable.lookup cId = some c →
      ProofLib.Arm64.V4.callConvToCallSig? c (hkdfStackOf csn s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (hkdfSymAddr pl s)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr hkdfToSliceAtom.id) ctx envCtx
      spqrHkdfToSlice_cc (688 + (544 + csn)) .sysv
      (FrameChunksAbLayout hkdfHintsDead.frameSize hkdfHintsDead.chunks) hkdfL1Dead := by
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit hkdfToSliceAtom pl ctx spqrHkdfToSlice_ccTable spqrHkdfToSlice_cc
    hkdfHintsDead hkdfL1Dead envCtx (544 + csn) (fun d => hkdfStackOf csn d.sym)
    rfl (by intro l hl; simp only [ProofLib.Arm64.V4.Arm64Loc.aapcs64Preserved, spqrHkdfToSlice_cc,
      List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; tauto)
    hkdfL1Dead_noTls hcode
    (Entails.trans (by sep_perm : ctx ⊢ AtomSep.emp) hven)
    hkdfL1Dead_atom_ok ?_ ?_ (hSyms := ?_)
  · intro d hd
    change d ∈ spqrHkdfToSlice_hints.callees at hd
    simp only [spqrHkdfToSlice_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hkdfStackOf] <;> omega
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    change desc ∈ spqrHkdfToSlice_hints.callees at hmem
    simp only [spqrHkdfToSlice_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hcc hsig hcall ⊢
    · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 0 1 calleeCc sig spec hcc hsig hcall⟩
    · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 1 1 calleeCc sig spec hcc hsig hcall⟩
    · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 2 2 calleeCc sig spec hcc hsig hcall⟩
    · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 3 3 calleeCc sig spec hcc hsig hcall⟩
    · exact ⟨rfl, by simpa [hkdfSymAddr, spqrHkdfToSlice_hints] using hCalls 7 4 calleeCc sig spec hcc hsig hcall⟩
    · exact ⟨rfl, by simpa [hkdfSymAddr, spqrHkdfToSlice_hints] using hCalls 12 4 calleeCc sig spec hcc hsig hcall⟩
  · intro desc hmem
    rw [hSym]
    change desc ∈ spqrHkdfToSlice_hints.syms at hmem
    simp only [spqrHkdfToSlice_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem hkdfExt_call_hmacNew (pl : LinkPlacement) (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (sret keyPtr : BitVec 64) (dqK : Dfrac) (key : List (BitVec 8)) :
    (hkdfExt pl F shaInv).calls 0 1
      (mkV4GprSpec 1 3 1 (hmacNewPre shaInv (sret, keyPtr, dqK, key))
        (hmacNewPost F shaInv (sret, keyPtr, dqK, key))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 0 1 _ (sret, keyPtr, dqK, key))))

private theorem hkdfExt_call_memcpy (pl : LinkPlacement) (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (dq : Dfrac) (src : List (BitVec 8)) (n : Nat) :
    (hkdfExt pl F shaInv).calls 1 1
      (mkV4GprSpec 1 3 1 (memcpyPre (dq, src, n)) (memcpyPost (dq, src, n))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 1 1 _ (dq, src, n)))

private theorem hkdfExt_call_sha256 (pl : LinkPlacement) (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : ShaState) (bs : List (BitVec 8)) :
    (hkdfExt pl F shaInv).calls 2 2
      (mkV4GprSpec 2 3 0 (shaCompPre shaInv (stPtr, blkPtr, dqBlk, st, bs))
        (shaCompPost F shaInv (stPtr, blkPtr, dqBlk, st, bs))) :=
  Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 2 2 _ (stPtr, blkPtr, dqBlk, st, bs))

private theorem hkdfExt_call_hmacFin (pl : LinkPlacement) (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (outPtr hmacPtr : BitVec 64) (key proc pend tail : List (BitVec 8)) :
    (hkdfExt pl F shaInv).calls 3 3
      (mkV4GprSpec 3 2 1 (hmacFinPre F shaInv (outPtr, hmacPtr, key, proc, pend, tail))
        (hmacFinPost F shaInv (outPtr, hmacPtr, key, proc, pend, tail))) :=
  Arm64EnvCtx.withCallFam_self _ 3 3 _ (outPtr, hmacPtr, key, proc, pend, tail)

/-! ## 3. Memory Slice, `Hmac<Sha256>` Layout, & Alloca Helpers -/

attribute [local simp] length_shaStateBytes length_hmacWith length_hmacIpad length_hkdfBlockAt

private theorem elim_bupd_wp {P Q : SepProp} [AtomSep.IPM.ElimBupd Q] (h : P ⊢ Q) : (|==> P) ⊢ Q :=
  Entails.trans (bupd_mono h)
    (by change AtomSep.IPM.IpmLogic.Entails (AtomSep.IPM.IpmLogic.bupd Q) Q
        exact AtomSep.IPM.ElimBupd.elim_bupd)

private theorem entails_sub {P A B R Q : SepProp}
    (hpull : P ⊢ A ∗ R) (hsub : A ⊢ B) (hcont : (B ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hpull (Entails.trans (sepConj_mono_left _ hsub) hcont)

private theorem entails_bupd_ptsTo (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hL : bs.length = n)
    {P R Q : SepProp} (hpull : P ⊢ ptsTo p .full bs ∗ R)
    (hcont : (ptsToUninit p n ∗ R) ⊢ |==> Q) : P ⊢ |==> Q :=
  Entails.trans hpull (Entails.trans (sepConj_mono_left _ (by rw [← hL]; exact ptsTo_uninit_of_full p bs))
    (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono hcont) (Entails.of_eq (AtomSep.bupd_trans Q)))))

private theorem entails_bupd_u64 (p : BitVec 64) (v : BitVec 64) {P R Q : SepProp}
    (hpull : P ⊢ ptsTo p .full (leBytes64 v) ∗ R)
    (hcont : (ptsToUninit p 8 ∗ R) ⊢ |==> Q) : P ⊢ |==> Q :=
  entails_bupd_ptsTo p (leBytes64 v) 8 (AtomSep.Pure.leBytes64_length v) hpull hcont

private theorem entails_bupd_u8_175 (ab0 : BitVec 64) (b : BitVec 8) {P R Q : SepProp}
    (hpull : P ⊢ (ptsTo (ab0 + 32#64) .full [b] ∗ ptsToUninit (ab0 + 33#64) 175) ∗ R)
    (hcont : (ptsToUninit (ab0 + 32#64) 176 ∗ R) ⊢ Q) : P ⊢ |==> Q := by
  refine Entails.trans hpull (Entails.trans (sepConj_mono_left _ ?_)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono hcont)))
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (ab0 + 32#64) [b]))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq ?_)))
  rw [show (176 : Nat) = 1 + 175 from rfl, ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
  rfl

private theorem entails_bupd_bs0_175 (ab0 : BitVec 64) (bs0 : List (BitVec 8)) {P R Q : SepProp}
    (hpull : P ⊢ (ptsTo (ab0 + 33#64) .full ((leBytes128 (word128OfBytesLE bs0 64)).drop 1) ∗
      ptsTo (ab0 + 48#64) .full (leBytes128 (word128OfBytesLE bs0 80)) ∗
      ptsTo (ab0 + 64#64) .full (leBytes128 (word128OfBytesLE bs0 96)) ∗
      ptsTo (ab0 + 80#64) .full (leBytes128 (word128OfBytesLE bs0 112)) ∗
      ptsTo (ab0 + 96#64) .full (leBytes128 (word128OfBytesLE bs0 128)) ∗
      ptsToUninit (ab0 + 112#64) 96) ∗ R)
    (hcont : (ptsToUninit (ab0 + 33#64) 175 ∗ R) ⊢ Q) : P ⊢ |==> Q := by
  refine Entails.trans hpull (Entails.trans (sepConj_mono_left _ ?_)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono hcont)))
  have h15 : ptsTo (ab0 + 33#64) .full ((leBytes128 (word128OfBytesLE bs0 64)).drop 1) ⊢
      |==> ptsToUninit (ab0 + 33#64) 15 := by
    have hl : ((leBytes128 (word128OfBytesLE bs0 64)).drop 1).length = 15 := by simp [AtomSep.Pure.leBytes128_length]
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  have h16 : ∀ (addr : BitVec 64) (off : Nat), ptsTo addr .full (leBytes128 (word128OfBytesLE bs0 off)) ⊢
      |==> ptsToUninit addr 16 := fun addr off => by
    have hl : (leBytes128 (word128OfBytesLE bs0 off)).length = 16 := AtomSep.Pure.leBytes128_length _
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  have hb := fun {A B A' B' : SepProp} (h1 : A ⊢ |==> A') (h2 : B ⊢ |==> B') =>
    Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj A' B')
  refine Entails.trans (hb h15 (hb (h16 _ 80) (hb (h16 _ 96) (hb (h16 _ 112) (hb (h16 _ 128) (bupd_intro _))))))
    (bupd_mono (Entails.of_eq ?_))
  rw [show (175 : Nat) = 15 + (16 + (16 + (16 + (16 + 96)))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem entails_bupd_sBs_176 (ab0 : BitVec 64) (sBs : List (BitVec 8)) (hsL : sBs.length = 144)
    {P R Q : SepProp}
    (hpull : P ⊢ (ptsTo (ab0 + 32#64) .full (leBytes64 0#64) ∗
      ptsTo (ab0 + 40#64) .full sBs ∗ ptsToUninit (ab0 + 184#64) 24) ∗ R)
    (hcont : (ptsToUninit (ab0 + 32#64) 176 ∗ R) ⊢ Q) : P ⊢ |==> Q := by
  refine Entails.trans hpull (Entails.trans (sepConj_mono_left _ ?_)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono hcont)))
  have h8 : ptsTo (ab0 + 32#64) .full (leBytes64 0#64) ⊢ |==> ptsToUninit (ab0 + 32#64) 8 := by
    simpa [AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (ab0 + 32#64) (leBytes64 0#64)
  have h144 : ptsTo (ab0 + 40#64) .full sBs ⊢ |==> ptsToUninit (ab0 + 40#64) 144 := by
    rw [← hsL]; exact ptsTo_uninit_of_full _ _
  refine Entails.trans (Entails.trans (sepConj_mono h8 (Entails.trans (sepConj_mono h144 (bupd_intro _))
      (AtomSep.bupd_sepConj _ _))) (AtomSep.bupd_sepConj _ _)) (bupd_mono (Entails.of_eq ?_))
  rw [show (176 : Nat) = 8 + (144 + 24) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem entails_unpack_hmacOwn (p : BitVec 64) (inSt opSt : ShaState) (n : Nat)
    {P R Q : SepProp}
    (hpull : P ⊢ HmacSha256Own p .full [] inSt n opSt ∗ R)
    (hcont : ∀ tail : List (BitVec 8), tail.length = 63 →
      (ptsTo p .full (HmacSha256Bytes [] tail inSt n opSt) ∗ R) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hpull ?_
  unfold HmacSha256Own
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
    (AtomSep.sepExists_elim fun tail => ?_)
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
    (AtomSep.pure_sepConj_elim_left fun ⟨_, _, _, ht, _⟩ => hcont tail (by simpa using ht))

private abbrev ptsTo16 (p : BitVec 64) (bs : List (BitVec 8)) (off : Nat) : SepProp :=
  ptsTo p .full (leBytes128 (word128OfBytesLE bs off))

private abbrev ptsTo32x16 (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo16 p bs 0 ∗ ptsTo16 (p + 16#64) bs 16

private abbrev ptsTo48x16 (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo16 p bs 96 ∗ ptsTo16 (p + 16#64) bs 112 ∗ ptsTo16 (p + 32#64) bs 128

private abbrev ptsTo96x16 (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo16 p bs 0 ∗ ptsTo16 (p + 16#64) bs 16 ∗ ptsTo16 (p + 32#64) bs 32 ∗
  ptsTo16 (p + 48#64) bs 48 ∗ ptsTo16 (p + 64#64) bs 64 ∗ ptsTo16 (p + 80#64) bs 80

private abbrev ptsTo144x16 (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo16 p bs 0 ∗ ptsTo16 (p + 16#64) bs 16 ∗ ptsTo16 (p + 32#64) bs 32 ∗
  ptsTo16 (p + 48#64) bs 48 ∗ ptsTo16 (p + 64#64) bs 64 ∗ ptsTo16 (p + 80#64) bs 80 ∗
  ptsTo16 (p + 96#64) bs 96 ∗ ptsTo16 (p + 112#64) bs 112 ∗ ptsTo16 (p + 128#64) bs 128

private abbrev ptsTo144b12 (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo16 p bs 0 ∗ ptsTo16 (p + 16#64) bs 16 ∗ ptsTo16 (p + 32#64) bs 32 ∗
  ptsTo16 (p + 48#64) bs 48 ∗ ptsTo16 (p + 64#64) bs 64 ∗ ptsTo16 (p + 80#64) bs 80 ∗
  ptsTo (p + 96#64) .full (leBytes64 (word64OfBytesLE bs 96)) ∗
  ptsTo16 (p + 104#64) bs 104 ∗ ptsTo16 (p + 120#64) bs 120 ∗
  ptsTo (p + 136#64) .full (leBytes64 (word64OfBytesLE bs 136))

private abbrev HkdfHdr (ab0 infoPtr : BitVec 64) (infoLen okmLen : Nat) : SepProp :=
  ptsToU64 ab0 .full (BitVec.ofNat 64 okmLen) ∗
  ptsToU64 (ab0 + 8#64) .full infoPtr ∗
  ptsToU64 (ab0 + 16#64) .full (BitVec.ofNat 64 infoLen) ∗
  ptsToU64 (ab0 + 24#64) .full (ab0 + 508#64)

private abbrev hkdfBs0 (F : ShaState → List (BitVec 8) → ShaState)
    (salt ikm prkTail : List (BitVec 8)) : List (BitVec 8) :=
  HmacSha256Bytes [] prkTail
    (F sha256IV (hmacIpad F (hkdfExtractBytes F salt ikm))) 1
    (F sha256IV (hmacOpad F (hkdfExtractBytes F salt ikm)))

private abbrev HmacFields352 (ab0 : BitVec 64) (pend tail : List (BitVec 8)) (pos : BitVec 8)
    (inSt opSt : ShaState) (n : Nat) : SepProp :=
  ptsTo (ab0 + 352#64) .full pend ∗ ptsTo (ab0 + 352#64 + BitVec.ofNat 64 pend.length) .full tail ∗
  ptsToU8 (ab0 + 415#64) .full pos ∗ ptsTo (ab0 + 416#64) .full (shaStateBytes inSt) ∗
  ptsToU64 (ab0 + 448#64) .full (BitVec.ofNat 64 n) ∗ ptsTo (ab0 + 456#64) .full (shaStateBytes opSt) ∗
  ptsToU64 (ab0 + 488#64) .full 1#64

private theorem bv_add_drop_le {p : BitVec 64} {n m : Nat}
    (hn : n < 2 ^ 64) (h1 : p.toNat + (n + m) ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 n).toNat + m ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  by_cases hm : m = 0
  · rw [hm]; exact Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 64))
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem tr8_ze64_tr32 (x : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 x) = BitVec.truncate 8 x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]

private theorem tr32_ze64_u8 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]

private theorem tr8_ofNat64 (n : Nat) :
    BitVec.truncate 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem tr32_ofNat64 (n : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem tr8_tr32_ofNat64 (n : Nat) :
    BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem ze32_ofNat8 {n : Nat} (h : n < 256) :
    BitVec.zeroExtend 32 (BitVec.ofNat 8 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt h]

private theorem ze64_ofNat8 {n : Nat} (h : n < 256) :
    BitVec.zeroExtend 64 (BitVec.ofNat 8 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt h]

private theorem ze64_ofNat32 {n : Nat} (h : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have h64 : n < 2 ^ 64 := Nat.lt_trans h (by decide : 2 ^ 32 < 2 ^ 64)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h64]

private theorem tr8_tr32_ofNat64_add1 (n : Nat) :
    BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 n) + 1#32) = BitVec.ofNat 8 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem ze64_tr32_ofNat64_add1 {n : Nat} (h : n + 1 < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n) + 1#32) = BitVec.ofNat 64 (n + 1) := by
  rw [tr32_ofNat64, show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add, ze64_ofNat32 h]

private theorem tr8_32_add_tr32_ofNat64 (n : Nat) :
    BitVec.truncate 8 (32#32 + BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 8 (32 + n) := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem ofNat64_add1 (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem ofNat64_add_ofNat64 (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem ofNat64_sub_ofNat64 {a b : Nat} (hba : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have h := BitVec.add_sub_cancel (BitVec.ofNat 64 (a - b)) (BitVec.ofNat 64 b)
  rw [ofNat64_add_ofNat64, Nat.sub_add_cancel hba] at h
  exact h

private theorem ule_32_ofNat64_false {n : Nat} (h : n < 32) :
    (!(32#64).ule (BitVec.ofNat 64 n)) = true := by
  rw [Bool.not_eq_true', BitVec.ule, decide_eq_false_iff_not,
    show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
  exact Nat.not_le.mpr h

private theorem ule_32_ofNat64_true {n : Nat} (hge : 32 ≤ n) (hlt : n < 2 ^ 64) :
    (!(32#64).ule (BitVec.ofNat 64 n)) = false := by
  rw [Bool.not_eq_false', BitVec.ule, decide_eq_true_iff,
    show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact hge

private theorem lt64_of_lt61 {n : Nat} (h : n < 2 ^ 61) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem lt64_of_le_maxOkm {n : Nat} (h : n ≤ hkdfMaxOkmLen) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem nat_64_add_mul64_div64 (k : Nat) : (64 + 64 * k) / 64 = 1 + k := by
  rw [show 64 + 64 * k = 64 * (1 + k) by rw [Nat.mul_add, Nat.mul_one], Nat.mul_div_cancel_left _ (by decide)]

private theorem nat_mul32_add_sub32 {ctr rem : Nat} (h32 : 32 ≤ rem) :
    32 * (ctr + 1) + (rem - 32) = 32 * ctr + rem := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_sub_of_le h32]

private theorem alloca592_sub_bnd {ab : AllocaId → BitVec 64} {k n : Nat}
    (hbnd : (ab 0).toNat + 592 ≤ 2 ^ 64)
    (hk : (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k) (hkn : k + n ≤ 592) :
    (ab 0 + BitVec.ofNat 64 k).toNat + n ≤ 2 ^ 64 := by
  rw [hk, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hkn _) hbnd

private theorem ofNat64_sub_255_ne_zero {n : Nat} (h : n < 255) :
    (BitVec.ofNat 64 n - 255#64 == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h0
  have ht := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at ht; omega

private theorem ofNat64_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
  omega

private theorem ofNat32_sub_63_ne_zero {n : Nat} (h : n < 63) :
    (BitVec.ofNat 32 n - 63#32 == 0#32) = false := by
  rw [beq_eq_false_iff_ne]; intro h0
  have ht := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at ht; omega

private theorem ule_64_ofNat64_true {n : Nat} (hge : 64 ≤ n) (hlt : n < 2 ^ 64) :
    (64#64).ule (BitVec.ofNat 64 n) = true := by
  rw [BitVec.ule, decide_eq_true_iff, show (64#64 : BitVec 64).toNat = 64 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact hge

private theorem ule_64_ofNat64_false {n : Nat} (hlt64 : n < 64) :
    (64#64).ule (BitVec.ofNat 64 n) = false := by
  rw [BitVec.ule, decide_eq_false_iff_not, show (64#64 : BitVec 64).toNat = 64 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt64 (by decide))]
  exact Nat.not_le.mpr hlt64

private theorem bv_min32 {n : Nat} (hn : n < 2 ^ 64) :
    (if (!(32#64).ule (BitVec.ofNat 64 n)) = true then BitVec.ofNat 64 n else 32#64) =
      BitVec.ofNat 64 (min n 32) := by
  by_cases h : n < 32
  · have hu : (!(32#64).ule (BitVec.ofNat 64 n)) = true := by
      simp only [Bool.not_eq_true', BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn]; omega
    rw [Nat.min_eq_left (by omega), hu]; rfl
  · have hu : (!(32#64).ule (BitVec.ofNat 64 n)) = false := by
      simp only [Bool.not_eq_false', BitVec.ule, decide_eq_true_iff, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn]; omega
    rw [Nat.min_eq_right (by omega), hu]; rfl

private theorem bv_sub_min32 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 (min n 32) = BitVec.ofNat 64 (n - min n 32) :=
  ofNat64_sub_ofNat64 (Nat.min_le_left n 32) hn

private theorem foldl_hmac_ipad (F : ShaState → List (BitVec 8) → ShaState) (key bs : List (BitVec 8)) :
    (chunks64 bs).foldl F (F sha256IV (hmacIpad F key)) =
      (chunks64 (hmacIpad F key ++ bs)).foldl F sha256IV := by
  rw [foldl_chunks64_append_of_dvd F sha256IV (by rw [length_hmacIpad]),
      foldl_chunks64_single F sha256IV (length_hmacIpad F key)]

private theorem foldl_hmac_ipad_nil (F : ShaState → List (BitVec 8) → ShaState) (key : List (BitVec 8)) :
    (chunks64 (hmacIpad F key ++ [])).foldl F sha256IV = F sha256IV (hmacIpad F key) := by
  rw [List.append_nil, foldl_chunks64_single F sha256IV (length_hmacIpad F key)]

private theorem foldl_hmac_append (F : ShaState → List (BitVec 8) → ShaState)
    (key a b : List (BitVec 8)) (ha : a.length % 64 = 0) :
    (chunks64 b).foldl F ((chunks64 (hmacIpad F key ++ a)).foldl F sha256IV) =
      (chunks64 (hmacIpad F key ++ (a ++ b))).foldl F sha256IV := by
  conv_rhs =>
    rw [← List.append_assoc,
        foldl_chunks64_append_of_dvd F sha256IV (by rw [List.length_append, length_hmacIpad]; omega)]

private theorem ptsTo_merge_at (base : BitVec 64) (dq : Dfrac) (xs ys : List (BitVec 8))
    (n : Nat) (hxs : xs.length = n) (hlen : xs.length + ys.length ≤ 2 ^ 64) :
    (ptsTo base dq xs ∗ ptsTo (base + BitVec.ofNat 64 n) dq ys) = ptsTo base dq (xs ++ ys) := by
  rw [ptsTo_append hlen, hxs]

private theorem ptsTo_split_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs = (ptsTo base dq (bs.take n) ∗ ptsTo (base + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs =>
    rw [← List.take_append_drop n bs,
        ptsTo_append (by rw [List.length_take_of_le hn, List.length_drop]; omega),
        List.length_take_of_le hn]

private theorem ptsTo_cons_split (base : BitVec 64) (k : Nat) (t0 : BitVec 8) (tail' : List (BitVec 8))
    (hlen : tail'.length + 1 ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 k) .full (t0 :: tail') =
      (ptsTo (base + BitVec.ofNat 64 k) .full [t0] ∗
       ptsTo (base + BitVec.ofNat 64 (k + 1)) .full tail') := by
  rw [show t0 :: tail' = [t0] ++ tail' from rfl, ptsTo_append (by simp; omega), List.length_singleton,
      AtomSep.atomAddr_add_off_add]

private theorem leBytes128_word128_slice {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE bs off) = (bs.drop off).take 16 :=
  AtomSep.Pure.leBytes128_word128OfBytesLE h

private theorem leBytes64_word64_slice {bs : List (BitVec 8)} {off : Nat} (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE bs off) = (bs.drop off).take 8 :=
  AtomSep.Pure.leBytes64_word64OfBytesLE h

private theorem ptsTo_slice_merge (p : BitVec 64) (bs : List (BitVec 8)) (off n m : Nat)
    (h : off + (n + m) ≤ bs.length) (hnm : n + m ≤ 2 ^ 64) :
    (ptsTo (p + BitVec.ofNat 64 off) .full ((bs.drop off).take n) ∗
      ptsTo (p + BitVec.ofNat 64 (off + n)) .full ((bs.drop (off + n)).take m)) =
    ptsTo (p + BitVec.ofNat 64 off) .full ((bs.drop off).take (n + m)) := by
  have hl1 : ((bs.drop off).take n).length = n := List.length_take_of_le (by simp; omega)
  have hl2 : ((bs.drop (off + n)).take m).length = m := List.length_take_of_le (by simp; omega)
  have hcat : (bs.drop off).take n ++ (bs.drop (off + n)).take m = (bs.drop off).take (n + m) := by
    have h1 : ((bs.drop off).take (n + m)).take n = (bs.drop off).take n := by rw [List.take_take]; simp
    have h2 : ((bs.drop off).take (n + m)).drop n = (bs.drop (off + n)).take m := by
      rw [List.drop_take, List.drop_drop, Nat.add_comm n m, Nat.add_sub_cancel]
    rw [← h1, ← h2, List.take_append_drop]
  rw [← hcat, ptsTo_append (by rw [hl1, hl2]; exact hnm), hl1, AtomSep.atomAddr_add_off_add]

private theorem ptsTo_merge_32_word128 (dst : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo32x16 dst bs = ptsTo dst .full bs := by
  dsimp only [ptsTo32x16, ptsTo16]
  rw [leBytes128_word128_slice (by omega), leBytes128_word128_slice (by omega),
      ptsTo_merge_at dst .full _ _ 16 (by simp; omega) (by simp; omega)]
  congr 1; simp only [List.drop_zero]
  have h1 : bs.take 16 ++ (bs.drop 16).take 16 = bs.take 32 := by
    rw [← show (bs.take 32).take 16 = bs.take 16 by rw [List.take_take]; simp,
        ← show (bs.take 32).drop 16 = (bs.drop 16).take 16 by rw [List.drop_take],
        List.take_append_drop]
  rw [h1, List.take_of_length_le (by omega)]

private theorem ptsTo_merge_144_word128 (dst : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 144) :
    ptsTo144x16 dst bs = ptsTo dst .full bs := by
  dsimp only [ptsTo144x16, ptsTo16]
  simp only [leBytes128_word128_slice (by omega : 0 + 16 ≤ bs.length),
    leBytes128_word128_slice (by omega : 16 + 16 ≤ bs.length),
    leBytes128_word128_slice (by omega : 32 + 16 ≤ bs.length),
    leBytes128_word128_slice (by omega : 48 + 16 ≤ bs.length),
    leBytes128_word128_slice (by omega : 64 + 16 ≤ bs.length),
    leBytes128_word128_slice (by omega : 80 + 16 ≤ bs.length),
    leBytes128_word128_slice (by omega : 96 + 16 ≤ bs.length),
    leBytes128_word128_slice (by omega : 112 + 16 ≤ bs.length),
    leBytes128_word128_slice (by omega : 128 + 16 ≤ bs.length)]
  have hm := fun (k : Nat) (hk : k + 16 ≤ 144) =>
    ptsTo_merge_at dst .full (bs.take k) ((bs.drop k).take 16) k (List.length_take_of_le (by omega)) (by simp; omega)
  have hcat : ∀ k, k + 16 ≤ 144 → bs.take k ++ (bs.drop k).take 16 = bs.take (k + 16) := fun k hk => by
    have h1 : (bs.take (k + 16)).take k = bs.take k := by rw [List.take_take]; simp
    have h2 : (bs.take (k + 16)).drop k = (bs.drop k).take 16 := by rw [List.drop_take]; simp
    rw [← h1, ← h2, List.take_append_drop]
  rw [show (bs.drop 0).take 16 = bs.take 16 by simp]
  rw [← sepConj_assoc, hm 16 (by decide), hcat 16 (by decide), ← sepConj_assoc, hm 32 (by decide), hcat 32 (by decide),
      ← sepConj_assoc, hm 48 (by decide), hcat 48 (by decide), ← sepConj_assoc, hm 64 (by decide), hcat 64 (by decide),
      ← sepConj_assoc, hm 80 (by decide), hcat 80 (by decide), ← sepConj_assoc, hm 96 (by decide), hcat 96 (by decide),
      ← sepConj_assoc, hm 112 (by decide), hcat 112 (by decide), hm 128 (by decide), hcat 128 (by decide),
      List.take_of_length_le (by omega)]

private theorem ptsTo_merge_80_word128 (p : BitVec 64) (bs : List (BitVec 8)) (hL : bs.length = 144) :
    (ptsTo16 p bs 64 ∗ ptsTo16 (p + 16#64) bs 80 ∗ ptsTo16 (p + 32#64) bs 96 ∗
      ptsTo16 (p + 48#64) bs 112 ∗ ptsTo16 (p + 64#64) bs 128) = ptsTo p .full (bs.drop 64) := by
  dsimp only [ptsTo16]
  have hm := fun (k : Nat) (hk : k + 16 ≤ 80) =>
    ptsTo_merge_at p .full ((bs.drop 64).take k) ((bs.drop (64 + k)).take 16) k
      (List.length_take_of_le (by simp [hL]; omega)) (by simp [hL]; omega)
  have hcat : ∀ k, k + 16 ≤ 80 → (bs.drop 64).take k ++ (bs.drop (64 + k)).take 16 = (bs.drop 64).take (k + 16) := by
    intro k hk
    have h1 : ((bs.drop 64).take (k + 16)).take k = (bs.drop 64).take k := by rw [List.take_take]; simp
    have h2 : ((bs.drop 64).take (k + 16)).drop k = (bs.drop (64 + k)).take 16 := by
      rw [List.drop_take, List.drop_drop, Nat.add_comm]; simp
    rw [← h1, ← h2, List.take_append_drop]
  simp only [leBytes128_word128_slice (by omega : 64 + 16 ≤ bs.length),
    leBytes128_word128_slice (by omega : 80 + 16 ≤ bs.length),
    leBytes128_word128_slice (by omega : 96 + 16 ≤ bs.length),
    leBytes128_word128_slice (by omega : 112 + 16 ≤ bs.length),
    leBytes128_word128_slice (by omega : 128 + 16 ≤ bs.length)]
  rw [← sepConj_assoc, hm 16 (by decide), hcat 16 (by decide), ← sepConj_assoc, hm 32 (by decide), hcat 32 (by decide),
      ← sepConj_assoc, hm 48 (by decide), hcat 48 (by decide), hm 64 (by decide), hcat 64 (by decide),
      List.take_of_length_le (by simp [hL])]

private theorem ptsTo_tail40_rechunk (p : BitVec 64) (bs : List (BitVec 8)) (hL : bs.length = 144) :
    (ptsTo16 (p + 8#64) bs 104 ∗ ptsTo16 (p + 24#64) bs 120 ∗
      ptsTo (p + 40#64) .full (leBytes64 (word64OfBytesLE bs 136))) =
    (ptsTo (p + 8#64) .full ((bs.drop 104).take 8) ∗
      ptsTo16 (p + 16#64) bs 112 ∗ ptsTo16 (p + 32#64) bs 128) := by
  dsimp only [ptsTo16]
  rw [leBytes128_word128_slice (off := 104) (by omega), leBytes128_word128_slice (off := 120) (by omega),
      leBytes64_word64_slice (off := 136) (by omega), leBytes128_word128_slice (off := 112) (by omega),
      leBytes128_word128_slice (off := 128) (by omega)]
  have h1 := ptsTo_slice_merge (p - 96#64) bs 104 16 16 (by omega) (by decide)
  have h2 := ptsTo_slice_merge (p - 96#64) bs 104 32 8 (by omega) (by decide)
  have h3 := ptsTo_slice_merge (p - 96#64) bs 104 8 16 (by omega) (by decide)
  have h4 := ptsTo_slice_merge (p - 96#64) bs 104 24 16 (by omega) (by decide)
  have ha : ∀ k : Nat, (p - 96#64) + BitVec.ofNat 64 (96 + k) = p + BitVec.ofNat 64 k := fun k => by
    rw [show BitVec.ofNat 64 (96 + k) = 96#64 + BitVec.ofNat 64 k by simp [BitVec.ofNat_add],
        ← BitVec.add_assoc, BitVec.sub_add_cancel]
  simp only [show (104 : Nat) = 96 + 8 from rfl, show (104 + 16 : Nat) = 96 + 24 from rfl,
    show (104 + 32 : Nat) = 96 + 40 from rfl, show (104 + 8 : Nat) = 96 + 16 from rfl,
    show (104 + 24 : Nat) = 96 + 32 from rfl, ha] at h1 h2 h3 h4
  rw [← sepConj_assoc, h1, h2, ← sepConj_assoc, h3, h4]

private theorem ptsTo_head16_merge (p : BitVec 64) (bs : List (BitVec 8)) (hL : bs.length = 144) :
    (ptsTo p .full (leBytes64 (word64OfBytesLE bs 96)) ∗
      ptsTo (p + 8#64) .full ((bs.drop 104).take 8)) = ptsTo16 p bs 96 := by
  dsimp only [ptsTo16]
  rw [leBytes128_word128_slice (off := 96) (by omega), leBytes64_word64_slice (off := 96) (by omega)]
  have h := ptsTo_slice_merge (p - 96#64) bs 96 8 8 (by omega) (by decide)
  have h0 : (p - 96#64) + 96#64 = p := BitVec.sub_add_cancel p 96#64
  have h8 : (p - 96#64) + 104#64 = p + 8#64 := by
    rw [show (104#64 : BitVec 64) = 96#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  simpa only [Nat.reduceAdd, h0, h8] using h

private theorem ptsTo_tail48_rechunk (p : BitVec 64) (bs : List (BitVec 8)) (hL : bs.length = 144) :
    (ptsTo p .full (leBytes64 (word64OfBytesLE bs 96)) ∗ ptsTo16 (p + 8#64) bs 104 ∗
      ptsTo16 (p + 24#64) bs 120 ∗ ptsTo (p + 40#64) .full (leBytes64 (word64OfBytesLE bs 136))) =
    ptsTo48x16 p bs := by
  dsimp only [ptsTo48x16]
  rw [ptsTo_tail40_rechunk p bs hL, ← sepConj_assoc, ptsTo_head16_merge p bs hL]

private theorem ptsTo_split_144_b12 (p : BitVec 64) (bs : List (BitVec 8)) (hL : bs.length = 144) :
    ptsTo p .full bs = ptsTo144b12 p bs := by
  dsimp only [ptsTo144b12]
  rw [← ptsTo_merge_144_word128 p bs hL]
  dsimp only [ptsTo144x16]
  have h := ptsTo_tail48_rechunk (p + 96#64) bs hL
  dsimp only [ptsTo48x16] at h
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at h
  rw [← h]

private theorem hmacBytes_byte63 {tail : List (BitVec 8)} {inSt opSt : ShaState} {n : Nat}
    (ht : tail.length = 63) :
    ((HmacSha256Bytes [] tail inSt n opSt).drop 48).take 16 = (tail.drop 48) ++ [0#8] := by
  unfold HmacSha256Bytes
  simp only [List.length_nil, List.nil_append, List.append_assoc]
  rw [List.drop_append_of_le_length (by omega), List.take_append]
  have hlen : (tail.drop 48).length = 15 := by simp [ht]
  rw [List.take_of_length_le (by omega), hlen]; simp

private theorem ptsTo_split_byte63 (p : BitVec 64) {tail : List (BitVec 8)}
    {inSt opSt : ShaState} {n : Nat} (ht : tail.length = 63) :
    ptsTo16 p (HmacSha256Bytes [] tail inSt n opSt) 48 =
      (ptsTo p .full (tail.drop 48) ∗ ptsToU8 (p + 15#64) .full 0#8) := by
  have hL : (HmacSha256Bytes [] tail inSt n opSt).length = 144 :=
    length_hmacSha256Bytes (pending := []) (tail := tail) (by simpa using ht)
  dsimp only [ptsTo16]
  rw [leBytes128_word128_slice (by omega), hmacBytes_byte63 ht,
      ptsTo_append (by simp [ht]), show (tail.drop 48).length = 15 by simp [ht]]
  rfl

private theorem hmacBytes_unpack_full (p : BitVec 64) {pend tail : List (BitVec 8)}
    {inSt opSt : ShaState} {n : Nat} (hpt : pend.length + tail.length = 63) :
    ptsTo p .full (HmacSha256Bytes pend tail inSt n opSt) =
      (ptsTo p .full pend ∗ ptsTo (p + BitVec.ofNat 64 pend.length) .full tail ∗
        ptsToU8 (p + 63#64) .full (BitVec.ofNat 8 pend.length) ∗
        ptsTo (p + 64#64) .full (shaStateBytes inSt) ∗
        ptsToU64 (p + 96#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo (p + 104#64) .full (shaStateBytes opSt) ∗
        ptsToU64 (p + 136#64) .full 1#64) := by
  unfold HmacSha256Bytes ptsToU8 ptsToU64
  have hl1 : pend.length + (tail ++ [BitVec.ofNat 8 pend.length] ++ shaStateBytes inSt ++
      leBytes64 (BitVec.ofNat 64 n) ++ shaStateBytes opSt ++ leBytes64 1#64).length ≤ 2 ^ 64 := by
    simp [AtomSep.Pure.leBytes64_length]; omega
  have hl2 : tail.length + ([BitVec.ofNat 8 pend.length] ++ shaStateBytes inSt ++
      leBytes64 (BitVec.ofNat 64 n) ++ shaStateBytes opSt ++ leBytes64 1#64).length ≤ 2 ^ 64 := by
    simp [AtomSep.Pure.leBytes64_length]; omega
  simp only [List.append_assoc]
  rw [ptsTo_append (by simpa [List.append_assoc] using hl1),
      ptsTo_append (by simpa [List.append_assoc] using hl2),
      ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]
  simp only [length_shaStateBytes, List.length_singleton, AtomSep.Pure.leBytes64_length,
    AtomSep.atomAddr_add_off_add, hpt]

private theorem hmacBytes_unpack_nil (p : BitVec 64) {tail : List (BitVec 8)}
    {inSt opSt : ShaState} {n : Nat} (ht : tail.length = 63) :
    ptsTo p .full (HmacSha256Bytes [] tail inSt n opSt) =
      (ptsTo p .full tail ∗ ptsToU8 (p + 63#64) .full 0#8 ∗
        ptsTo (p + 64#64) .full (shaStateBytes inSt) ∗
        ptsToU64 (p + 96#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo (p + 104#64) .full (shaStateBytes opSt) ∗ ptsToU64 (p + 136#64) .full 1#64) := by
  rw [hmacBytes_unpack_full p (by simpa using ht)]
  simp [ptsTo_nil, AtomSep.emp_sepConj]

private theorem hmacBytes_drop96_ptsTo (p : BitVec 64) {pend tail : List (BitVec 8)}
    {inSt opSt : ShaState} {n : Nat} (hpt : pend.length + tail.length = 63) :
    (ptsToU64 (p + 96#64) .full (BitVec.ofNat 64 n) ∗
      ptsTo (p + 104#64) .full (shaStateBytes opSt) ∗ ptsToU64 (p + 136#64) .full 1#64) =
    ptsTo (p + 96#64) .full ((HmacSha256Bytes pend tail inSt n opSt).drop 96) := by
  unfold HmacSha256Bytes ptsToU64
  have hpre96 : (pend ++ tail ++ [BitVec.ofNat 8 pend.length] ++ shaStateBytes inSt).length = 96 := by
    simp; omega
  have hre : pend ++ tail ++ [BitVec.ofNat 8 pend.length] ++ shaStateBytes inSt ++
      leBytes64 (BitVec.ofNat 64 n) ++ shaStateBytes opSt ++ leBytes64 1#64 =
      (pend ++ tail ++ [BitVec.ofNat 8 pend.length] ++ shaStateBytes inSt) ++
        (leBytes64 (BitVec.ofNat 64 n) ++ (shaStateBytes opSt ++ leBytes64 1#64)) := by
    simp [List.append_assoc]
  rw [hre, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]),
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]
  simp only [AtomSep.Pure.leBytes64_length, length_shaStateBytes, AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem hmacTail48_rechunk (p : BitVec 64) {pend tail : List (BitVec 8)}
    {inSt opSt : ShaState} {n : Nat} (hpt : pend.length + tail.length = 63) :
    (ptsToU64 (p + 96#64) .full (BitVec.ofNat 64 n) ∗
      ptsTo (p + 104#64) .full (shaStateBytes opSt) ∗ ptsToU64 (p + 136#64) .full 1#64) =
    ptsTo48x16 (p + 96#64) (HmacSha256Bytes pend tail inSt n opSt) := by
  set wBs := HmacSha256Bytes pend tail inSt n opSt
  have hwL : wBs.length = 144 := length_hmacSha256Bytes hpt
  rw [hmacBytes_drop96_ptsTo p hpt]
  dsimp only [ptsTo48x16, ptsTo16]
  have h1 := ptsTo_slice_merge p wBs 96 16 16 (by omega) (by decide)
  have h2 := ptsTo_slice_merge p wBs 96 32 16 (by omega) (by decide)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at h1 h2 ⊢
  rw [leBytes128_word128_slice (off := 96) (by omega),
      leBytes128_word128_slice (off := 112) (by omega),
      leBytes128_word128_slice (off := 128) (by omega),
      ← sepConj_assoc, h1, h2, List.take_of_length_le (by simp [hwL])]

private theorem hmacHead96_rechunk (p : BitVec 64) {pend tail : List (BitVec 8)}
    {inSt opSt : ShaState} {n : Nat} (hpt : pend.length + tail.length = 63) :
    (ptsTo p .full pend ∗ ptsTo (p + BitVec.ofNat 64 pend.length) .full tail ∗
      ptsTo (p + 63#64) .full [BitVec.truncate 8 (BitVec.ofNat 64 pend.length)] ∗
      ptsTo (p + 64#64) .full (shaStateBytes inSt)) =
    ptsTo96x16 p (HmacSha256Bytes pend tail inSt n opSt) := by
  set wBs := HmacSha256Bytes pend tail inSt n opSt
  have hwL : wBs.length = 144 := length_hmacSha256Bytes hpt
  have hpos : BitVec.truncate 8 (BitVec.ofNat 64 pend.length) = BitVec.ofNat 8 pend.length := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hpos]
  have hw96 : wBs.take 96 = pend ++ tail ++ [BitVec.ofNat 8 pend.length] ++ shaStateBytes inSt := by
    show (HmacSha256Bytes pend tail inSt n opSt).take 96 = _
    unfold HmacSha256Bytes
    rw [List.take_append_of_le_length (by simp [length_shaStateBytes]; omega),
        List.take_append_of_le_length (by simp [length_shaStateBytes]; omega),
        List.take_append_of_le_length (by simp [length_shaStateBytes]; omega)]
    exact List.take_of_length_le (by simp [length_shaStateBytes]; omega)
  have h96 : (ptsTo p .full pend ∗ ptsTo (p + BitVec.ofNat 64 pend.length) .full tail ∗
      ptsTo (p + 63#64) .full [BitVec.ofNat 8 pend.length] ∗
      ptsTo (p + 64#64) .full (shaStateBytes inSt)) = ptsTo p .full (wBs.take 96) := by
    rw [hw96, ptsTo_append (by simp [length_shaStateBytes]; omega),
        ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
    simp only [List.length_append, List.length_singleton, hpt, Nat.reduceAdd, sepConj_assoc]
  rw [h96]
  dsimp only [ptsTo96x16, ptsTo16]
  have hm1 := ptsTo_slice_merge p wBs 0 16 16 (by omega) (by decide)
  have hm2 := ptsTo_slice_merge p wBs 0 32 16 (by omega) (by decide)
  have hm3 := ptsTo_slice_merge p wBs 0 48 16 (by omega) (by decide)
  have hm4 := ptsTo_slice_merge p wBs 0 64 16 (by omega) (by decide)
  have hm5 := ptsTo_slice_merge p wBs 0 80 16 (by omega) (by decide)
  simp only [BitVec.add_zero, List.drop_zero, Nat.reduceAdd] at hm1 hm2 hm3 hm4 hm5
  rw [leBytes128_word128_slice (off := 0) (by omega), leBytes128_word128_slice (off := 16) (by omega),
      leBytes128_word128_slice (off := 32) (by omega), leBytes128_word128_slice (off := 48) (by omega),
      leBytes128_word128_slice (off := 64) (by omega), leBytes128_word128_slice (off := 80) (by omega)]
  simp only [List.drop_zero]
  rw [← sepConj_assoc, hm1, ← sepConj_assoc, hm2, ← sepConj_assoc, hm3, ← sepConj_assoc, hm4, hm5]

private theorem hkdf_ab0_off :
    (ProofLib.Arm64.V4.frameChunkAllocaOffAux (-(hkdfHintsDead.frameSize : Int)) 0 hkdfHintsDead.chunks).getD
      (-(hkdfHintsDead.frameSize : Int)) = -688 := by
  decide +kernel

private theorem alloca592_facts {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout hkdfHintsDead.frameSize hkdfHintsDead.chunks ab)
    (hbnd : (ab 0).toNat + 592 ≤ 2 ^ 64) :
    (ab 0).toNat % 8 = 0 ∧ (ab 0).toNat + 592 ≤ 2 ^ 64 ∧
      ∀ k, k < 592 → (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k ∧
        (k % 8 = 0 → (ab 0 + BitVec.ofNat 64 k).toNat % 8 = 0) ∧
        (k % 4 = 0 → (ab 0 + BitVec.ofNat 64 k).toNat % 4 = 0) := by
  obtain ⟨sp0, hsp16, habEq⟩ := hab
  have hal16 : (ab 0).toNat % 16 = 0 := by
    rw [habEq]; unfold ProofLib.Arm64.V4.frameChunksAb; dsimp only; rw [hkdf_ab0_off]
    have hneg : BitVec.ofInt 64 (-688) = 0xfffffffffffffd50#64 := by decide
    change (sp0 + BitVec.ofInt 64 (-688)).toNat % 16 = 0
    rw [hneg, BitVec.toNat_add]
    have hval : (0xfffffffffffffd50#64 : BitVec 64).toNat = 18446744073709550928 := rfl
    rw [hval]; omega
  refine ⟨by omega, hbnd, fun k hk => ?_⟩
  have hadd : (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, fun _ => by omega, fun _ => by omega⟩

private theorem hkdfExpandTail_take_step (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (okmLen k chunk : Nat)
    (h1 : 32 * k + chunk ≤ okmLen) (h2 : chunk ≤ 32) :
    (hkdfExpandTail F prk info 0 okmLen).take (32 * k + chunk) =
      (hkdfExpandTail F prk info 0 okmLen).take (32 * k) ++ (hkdfBlockAt F prk info k).take chunk := by
  rw [KdfExpandPure.hkdfExpandTail_zero_eq_hkdfExpand, CryptoGames.HKDF.hkdfExpand]
  by_cases hc : chunk = 0
  · subst hc; simp
  have hk1 : k + 1 ≤ (okmLen + 31) / 32 := by omega
  have htk1 := KdfPure.hkdfExpand_full_blocks F prk info (k + 1) ((okmLen + 31) / 32) hk1
  have htk0 := KdfPure.hkdfExpand_full_blocks F prk info k ((okmLen + 31) / 32) (by omega)
  have htakeL : ((CryptoGames.HKDF.hkdfBlocks F prk info ((okmLen + 31) / 32)).flatten).take (32 * k + chunk) =
      ((CryptoGames.HKDF.hkdfBlocks F prk info (k + 1)).flatten).take (32 * k + chunk) := by
    rw [← htk1, List.take_take, Nat.min_eq_left (by omega)]
  have heq : ∀ j, KdfPure.hkdfBlock F prk info j = hkdfBlockAt F prk info j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [KdfPure.hkdfBlock, hkdfBlockAt, ih]
  rw [List.take_take, Nat.min_eq_left h1, List.take_take, Nat.min_eq_left (by omega),
      htakeL, KdfPure.hkdfExpand_step_prefix F prk info (by omega) (by omega), ← htk0,
      Nat.add_sub_cancel_left, heq]

/-! ## 4. Shared Block Context & Epilogue (Blocks 10–11) -/

private def hkdfPre (shaInv : SepProp)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    ⌜a0 = saltPtr ∧ a1 = BitVec.ofNat 64 salt.length ∧
      a2 = ikmPtr ∧ a3 = BitVec.ofNat 64 ikm.length ∧
      a4 = infoPtr ∧ a5 = BitVec.ofNat 64 info.length ∧
      a6 = okmPtr ∧ a7 = BitVec.ofNat 64 okmLen ∧
      saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧ salt.length < 2 ^ 60 ∧
      ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧ ikm.length < 2 ^ 60 ∧
      infoPtr.toNat + info.length ≤ 2 ^ 64 ∧ info.length < 2 ^ 60 ∧
      okmPtr.toNat + okmLen ≤ 2 ^ 64 ∧ okmLen ≤ hkdfMaxOkmLen⌝ ∗
    shaInv ∗ ptsTo saltPtr dqSalt salt ∗ ptsTo ikmPtr dqIkm ikm ∗
    ptsTo infoPtr dqInfo info ∗ ptsToUninit okmPtr okmLen
  | _ => ⌜False⌝

private def hkdfPost (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) (_ _ : List (BitVec 64)) : SepProp :=
  shaInv ∗ ptsTo saltPtr dqSalt salt ∗ ptsTo ikmPtr dqIkm ikm ∗
  ptsTo infoPtr dqInfo info ∗ ptsTo okmPtr .full (hkdfToSliceUnchecked F salt ikm info okmLen)

private abbrev HkdfCallerFrame (saltPtr ikmPtr infoPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) : SepProp :=
  ptsTo saltPtr dqSalt salt ∗ ptsTo ikmPtr dqIkm ikm ∗ ptsTo infoPtr dqInfo info

private abbrev hkdfXs (saltPtr ikmPtr infoPtr okmPtr : BitVec 64)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) : List (BitVec 64) :=
  [saltPtr, BitVec.ofNat 64 salt.length, ikmPtr, BitVec.ofNat 64 ikm.length,
   infoPtr, BitVec.ofNat 64 info.length, okmPtr, BitVec.ofNat 64 okmLen]

private abbrev hkdfCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) (xs : List (BitVec 64))
    (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased :=
  { prog := hkdfProg
    ext := hkdfExt pl F shaInv
    cfg := {}
    onExit := fun o _ => onExit o
    fn := hkdfL1Dead
    ab := ab
    post := fun rets => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic hkdfL1Dead.allocas ab ∗
      ProofLib.Arm64.V4.Bridges.matchGprList 1 rets
        (hkdfPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen xs)) }

private structure HkdfBnds (info : List (BitVec 8)) (infoPtr okmPtr : BitVec 64)
    (okmLen : Nat) (ab : AllocaId → BitVec 64) : Prop where
  hab : FrameChunksAbLayout hkdfHintsDead.frameSize hkdfHintsDead.chunks ab
  hbnd : (ab 0).toNat + 592 ≤ 2 ^ 64
  hnb : infoPtr.toNat + info.length ≤ 2 ^ 64
  hnl : info.length < 2 ^ 60
  hob : okmPtr.toNat + okmLen ≤ 2 ^ 64
  hokmLe : okmLen ≤ hkdfMaxOkmLen

private theorem hkdfL1Dead_allocas : hkdfL1Dead.allocas = [{ size := 592, align := 16 }] := rfl

private abbrev HkdfLoopPre (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info prkTail : List (BitVec 8)) (okmLen : Nat)
    (ab : AllocaId → BitVec 64) (rem ctr : Nat) : SepProp :=
  ptsToUninit (ab 0 + 32#64) 176 ∗ ptsToUninit (ab 0 + 352#64) 156 ∗ ptsToUninit (ab 0 + 540#64) 52 ∗
  shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
  ptsTo okmPtr .full ((hkdfToSliceUnchecked F salt ikm info okmLen).take (32 * ctr)) ∗
  ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr)) rem ∗
  HkdfHdr (ab 0) infoPtr info.length okmLen ∗
  ptsTo (ab 0 + 208#64) .full (hkdfBs0 F salt ikm prkTail) ∗
  ptsTo (ab 0 + 508#64) .full (hkdfBlockAt F (hkdfExtractBytes F salt ikm) info (ctr - 1))

private abbrev HkdfLoopTarget (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info prkTail : List (BitVec 8)) (okmLen : Nat)
    (ab : AllocaId → BitVec 64) (rem ctr : Nat) : Prop :=
  (|==> HkdfLoopPre F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info prkTail okmLen ab rem ctr) ⊢
  (hkdfCtx onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen
    (hkdfXs saltPtr ikmPtr infoPtr okmPtr salt ikm info okmLen) ab).wpBlk 25
    ([ab 0 + 592#64, okmPtr + BitVec.ofNat 64 (32 * ctr), BitVec.ofNat 64 info.length,
      BitVec.ofNat 64 rem, BitVec.ofNat 64 ctr, ab 0 + 352#64, ab 0 + 352#64, 64#64].map (.int .w64))

section HkdfBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {F : ShaState → List (BitVec 8) → ShaState} {shaInv : SepProp}
  {saltPtr ikmPtr infoPtr okmPtr : BitVec 64} {dqSalt dqIkm dqInfo : Dfrac}
  {salt ikm info : List (BitVec 8)} {okmLen : Nat}
  {ab : AllocaId → BitVec 64}

private theorem hkdf_blk11 {retV : BitVec 64} {xs : List (BitVec 64)}
    (hbnd : (ab 0).toNat + 592 ≤ 2 ^ 64) :
    (|==> (ptsToUninit (ab 0) 592 ∗ shaInv ∗
      HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
      ptsTo okmPtr .full (hkdfToSliceUnchecked F salt ikm info okmLen))) ⊢
    (hkdfCtx onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen xs ab).wpBlk
      11 [.int .w64 retV] := by
  prog_enter
  prog_pure_n 2
  refine elim_bupd_wp ?_
  prog_alloca_split (ab 0) into [32, 16, 16, 16, 16, 112, 16, 16, 16, 16, 320]
  prog_steps_block
  dsimp only [hkdfCtx]
  rw [hkdfL1Dead_allocas]
  prog_reclaim
  unfold HkdfCallerFrame hkdfPost
  simp only [ProofLib.Arm64.V4.Bridges.matchGprList]
  sep_perm

private theorem hkdf_blk10 {retV unkV : BitVec 64} {xs : List (BitVec 64)}
    (hbnd : (ab 0).toNat + 592 ≤ 2 ^ 64) (hokmLe : okmLen ≤ hkdfMaxOkmLen) :
    (|==> (ptsToUninit (ab 0 + 8#64) 584 ∗ shaInv ∗
      HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
      ptsTo okmPtr .full (hkdfToSliceUnchecked F salt ikm info okmLen) ∗
      ptsToU64 (ab 0) .full (BitVec.ofNat 64 okmLen))) ⊢
    (hkdfCtx onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen xs ab).wpBlk
      10 [.int .w64 retV, .int .w64 unkV] := by
  prog_enter
  prog_pure_n 1
  refine elim_bupd_wp ?_
  prog_steps_block
  prog_branch_false by
    rw [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold hkdfMaxOkmLen at hokmLe; omega)]
    unfold hkdfMaxOkmLen at hokmLe; simp; omega
  refine Entails.trans ?_ (hkdf_blk11 hbnd)
  prog_reclaim

/-! ## 5a. Multi-Block HKDF-Expand Loop (Blocks 24, 34–36, 23, 25–33, 40–41) -/

set_option maxHeartbeats 400000 in
private theorem hkdf_loop_blk24 {prkTail newProc newPend newTail : List (BitVec 8)}
    {oldPos : BitVec 8} {rem ctr : Nat}
    (hb : HkdfBnds info infoPtr okmPtr okmLen ab)
    (hpt : prkTail.length = 63) (hctr1 : 1 ≤ ctr) (hremPos : 0 < rem) (hsum : 32 * ctr + rem = okmLen)
    (hproc : newProc.length % 64 = 0) (hpend : newPend.length ≤ 63)
    (htail : newPend.length + newTail.length = 63)
    (heq : newProc ++ newPend =
      hkdfBlockAt F (hkdfExtractBytes F salt ikm) info (ctr - 1) ++ info ++ [BitVec.ofNat 8 (ctr + 1)])
    (hcnt : 1 + newProc.length / 64 < 2 ^ 55)
    (hLoop : ∀ m < rem, ∀ ctr', 1 ≤ ctr' → 0 < m → 32 * ctr' + m = okmLen →
      HkdfLoopTarget onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
        salt ikm info prkTail okmLen ab m ctr') :
    (|==> (ptsToUninit (ab 0 + 32#64) 176 ∗ shaInv ∗
      HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
      ptsTo okmPtr .full ((hkdfToSliceUnchecked F salt ikm info okmLen).take (32 * ctr)) ∗
      ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr)) rem ∗
      HkdfHdr (ab 0) infoPtr info.length okmLen ∗
      ptsTo (ab 0 + 208#64) .full (hkdfBs0 F salt ikm prkTail) ∗
      HmacFields352 (ab 0) newPend newTail oldPos
        ((chunks64 (hmacIpad F (hkdfExtractBytes F salt ikm) ++ newProc)).foldl F sha256IV)
        (F sha256IV (hmacOpad F (hkdfExtractBytes F salt ikm))) (1 + newProc.length / 64) ∗
      ptsToUninit (ab 0 + 496#64) 12 ∗
      ptsTo (ab 0 + 508#64) .full (hkdfBlockAt F (hkdfExtractBytes F salt ikm) info (ctr - 1)) ∗
      ptsToUninit (ab 0 + 540#64) 52)) ⊢
    (hkdfCtx onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen
      (hkdfXs saltPtr ikmPtr infoPtr okmPtr salt ikm info okmLen) ab).wpBlk 24
      ([ab 0 + 592#64, okmPtr + BitVec.ofNat 64 (32 * ctr), BitVec.ofNat 64 (min rem 32),
        BitVec.ofNat 64 info.length, BitVec.ofNat 64 rem, BitVec.ofNat 64 ctr,
        ab 0 + 352#64, ab 0 + 352#64, BitVec.ofNat 64 newPend.length].map (.int .w64)) := by
  have ⟨hab, hbnd, _, _, hob, hokmLe⟩ := hb
  obtain ⟨_, _, ha_k⟩ := alloca592_facts hab hbnd
  set prk := hkdfExtractBytes F salt ikm
  set bs0 := hkdfBs0 F salt ikm prkTail
  have hbs0L : bs0.length = 144 := length_hmacSha256Bytes (pending := []) (tail := prkTail) (by simpa using hpt)
  set wBs := HmacSha256Bytes newPend newTail
    ((chunks64 (hmacIpad F prk ++ newProc)).foldl F sha256IV)
    (1 + newProc.length / 64) (F sha256IV (hmacOpad F prk))
  have hwBsL : wBs.length = 144 := length_hmacSha256Bytes htail
  set prev := hkdfBlockAt F prk info (ctr - 1)
  have hprevL : prev.length = 32 := length_hkdfBlockAt F prk info (ctr - 1)
  set chunk := min rem 32
  have hc_le32 : chunk ≤ 32 := Nat.min_le_right _ _
  have hc_leRem : chunk ≤ rem := Nat.min_le_left _ _
  have hokmLenLt : okmLen < 2 ^ 64 := lt64_of_le_maxOkm hokmLe
  have hremLe : rem ≤ okmLen := by rw [← hsum]; exact Nat.le_add_left rem _
  have hremLt64 : rem < 2 ^ 64 := Nat.lt_of_le_of_lt hremLe hokmLenLt
  have h32ctrLe : 32 * ctr ≤ okmLen := by rw [← hsum]; exact Nat.le_add_right _ rem
  have h32ctr_chunk_le : 32 * ctr + chunk ≤ okmLen := by
    rw [← hsum]; exact Nat.add_le_add_left hc_leRem _
  have ha540_32 : (ab 0 + 540#64).toNat + 32 ≤ 2 ^ 64 := alloca592_sub_bnd hbnd (ha_k 540 (by decide)).1 (by decide)
  have ha32_144 : (ab 0 + 32#64).toNat + 144 ≤ 2 ^ 64 := alloca592_sub_bnd hbnd (ha_k 32 (by decide)).1 (by decide)
  prog_enter
  prog_pure_n 1
  refine elim_bupd_wp ?_
  have ht48 := hmacTail48_rechunk (ab 0 + 352#64) (pend := newPend) (tail := newTail)
    (inSt := (chunks64 (hmacIpad F prk ++ newProc)).foldl F sha256IV)
    (opSt := F sha256IV (hmacOpad F prk)) (n := 1 + newProc.length / 64) htail
  dsimp only [ptsTo48x16, ptsTo16] at ht48
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at ht48
  refine entails_sub (by unfold HmacFields352; sep_perm) (Entails.of_eq ht48) ?_
  prog_alloca_split (ab 0 + 32#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16, 32]
  prog_alloca_split (ab 0 + 540#64) into [32, 20]
  rw [← ptsTo_merge_32_word128 (ab 0 + 508#64) prev hprevL]
  dsimp only [ptsTo32x16, ptsTo16]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block
  have hh96 := hmacHead96_rechunk (ab 0 + 352#64) (pend := newPend) (tail := newTail)
    (inSt := (chunks64 (hmacIpad F prk ++ newProc)).foldl F sha256IV)
    (opSt := F sha256IV (hmacOpad F prk)) (n := 1 + newProc.length / 64) htail
  dsimp only [ptsTo96x16, ptsTo16] at hh96
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hh96
  refine entails_sub (by sep_perm) (Entails.of_eq hh96) ?_
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.asInt]
  have hm32 := ptsTo_merge_144_word128 (ab 0 + 32#64) wBs hwBsL
  dsimp only [ptsTo144x16, ptsTo16] at hm32
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm32
  refine entails_sub (by sep_perm) (Entails.of_eq hm32) ?_
  prog_ext_call! (hkdfExt_call_hmacFin pl F shaInv (ab 0 + 540#64) (ab 0 + 32#64) prk newProc newPend newTail) => _r
  · exact ⟨rfl, rfl, ha540_32, (ha_k 32 (by decide)).2.1 (by decide), ha32_144, hproc, hpend, htail, hcnt⟩
  rw [heq]
  have hT_eq : hmacWith F prk (prev ++ info ++ [BitVec.ofNat 8 (ctr + 1)]) = hkdfBlockAt F prk info ctr := by
    obtain ⟨k, rfl⟩ : ∃ k, ctr = k + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hctr1); rfl
  rw [hT_eq]
  set Tk := hkdfBlockAt F prk info ctr
  have hTkL : Tk.length = 32 := length_hkdfBlockAt F prk info ctr
  prog_steps_block
  have hTk_split := ptsTo_split_at (ab 0 + 540#64) .full Tk chunk (by rw [hTkL]; exact hc_le32) (by rw [hTkL]; decide)
  have hokm_split : ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr)) rem =
      (ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr)) chunk ∗
       ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr) + BitVec.ofNat 64 chunk) (rem - chunk)) := by
    have hrem_eq : rem = chunk + (rem - chunk) := (Nat.add_sub_of_le hc_leRem).symm
    conv_lhs => rw [hrem_eq]
    exact ptsToUninit_add (by rw [← hrem_eq]; exact Nat.le_of_lt hremLt64)
  rw [hTk_split, hokm_split]
  prog_ext_call! (hkdfExt_call_memcpy pl F shaInv .full (Tk.take chunk) chunk) => _r
  · exact ⟨rfl, List.length_take_of_le (by rw [hTkL]; exact hc_le32), Nat.lt_of_le_of_lt hc_le32 (by decide),
      bv_add_drop_le (Nat.lt_of_le_of_lt h32ctrLe hokmLenLt) (Nat.le_trans (Nat.add_le_add_left h32ctr_chunk_le _) hob),
      Nat.le_trans (Nat.add_le_add_left hc_le32 _) ha540_32⟩
  have hokm_len : (hkdfToSliceUnchecked F salt ikm info okmLen).length = okmLen := by
    rw [hkdfToSliceUnchecked_eq_expandTail]; exact KdfExpandPure.length_hkdfExpandTail F prk info 0 okmLen
  have hokm_merge :
      (ptsTo okmPtr .full ((hkdfToSliceUnchecked F salt ikm info okmLen).take (32 * ctr)) ∗
        ptsTo (okmPtr + BitVec.ofNat 64 (32 * ctr)) .full (Tk.take chunk)) =
      ptsTo okmPtr .full ((hkdfToSliceUnchecked F salt ikm info okmLen).take (32 * ctr + chunk)) := by
    have hstep : (hkdfToSliceUnchecked F salt ikm info okmLen).take (32 * ctr + chunk) =
        (hkdfToSliceUnchecked F salt ikm info okmLen).take (32 * ctr) ++ Tk.take chunk := by
      rw [hkdfToSliceUnchecked_eq_expandTail]
      exact hkdfExpandTail_take_step F prk info okmLen ctr chunk h32ctr_chunk_le hc_le32
    have htkL1 : ((hkdfToSliceUnchecked F salt ikm info okmLen).take (32 * ctr)).length = 32 * ctr :=
      List.length_take_of_le (by rw [hokm_len]; exact h32ctrLe)
    have htkL2 : (Tk.take chunk).length = chunk := List.length_take_of_le (by rw [hTkL]; exact hc_le32)
    rw [hstep, ptsTo_append (by rw [htkL1, htkL2]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt h32ctr_chunk_le hokmLenLt)), htkL1]
  have hTk_2x16 : (ptsTo (ab 0 + 540#64) .full (Tk.take chunk) ∗
      ptsTo (ab 0 + 540#64 + BitVec.ofNat 64 chunk) .full (Tk.drop chunk)) =
      (ptsTo (ab 0 + 540#64) .full (leBytes128 (word128OfBytesLE Tk 0)) ∗
       ptsTo (ab 0 + 556#64) .full (leBytes128 (word128OfBytesLE Tk 16))) := by
    rw [← hTk_split, ← ptsTo_merge_32_word128 (ab 0 + 540#64) Tk hTkL]
    dsimp only [ptsTo32x16, ptsTo16]
    rw [AtomSep.atomAddr_add_off_add]
  refine entails_sub (by sep_perm) (Entails.of_eq (congrArg₂ (· ∗ ·) hokm_merge hTk_2x16)) ?_
  unfold HkdfHdr
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  have hm352 := ptsTo_merge_144_word128 (ab 0 + 352#64) wBs hwBsL
  have hm508 := ptsTo_merge_32_word128 (ab 0 + 508#64) Tk hTkL
  have hm540 := ptsTo_merge_32_word128 (ab 0 + 540#64) Tk hTkL
  dsimp only [ptsTo144x16, ptsTo32x16, ptsTo16] at hm352 hm508 hm540
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm352 hm508 hm540
  refine entails_sub (by sep_perm) (Entails.of_eq (congrArg₂ (· ∗ ·) hm352 (congrArg₂ (· ∗ ·) hm508 hm540))) ?_
  by_cases hdone : rem ≤ 32
  · have hc_eq : chunk = rem := Nat.min_eq_left hdone
    have hrem_sub : BitVec.ofNat 64 rem - BitVec.ofNat 64 chunk = 0#64 := by rw [hc_eq]; simp
    prog_branch_true by rw [hrem_sub]; decide
    refine Entails.trans ?_ (hkdf_blk10 hbnd hokmLe)
    rw [show (hkdfToSliceUnchecked F salt ikm info okmLen).take (32 * ctr + chunk) =
          hkdfToSliceUnchecked F salt ikm info okmLen by rw [hc_eq, hsum, List.take_of_length_le (Nat.le_of_eq hokm_len)],
        show rem - chunk = 0 by rw [hc_eq, Nat.sub_self], ptsToUninit_zero]
    refine entails_bupd_u64 (ab 0 + 8#64) infoPtr (by sep_perm) ?_
    refine entails_bupd_u64 (ab 0 + 16#64) (BitVec.ofNat 64 info.length) (by sep_perm) ?_
    refine entails_bupd_u64 (ab 0 + 24#64) (ab 0 + 508#64) (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 208#64) bs0 144 hbs0L (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 352#64) wBs 144 hwBsL (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 508#64) Tk 32 hTkL (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 540#64) Tk 32 hTkL (by sep_perm) ?_
    prog_reclaim
    unfold ptsToU64; sep_perm
  · have hremGt32 : 32 < rem := Nat.lt_of_not_le hdone
    have hremGe32 : 32 ≤ rem := Nat.le_of_lt hremGt32
    have hc32 : chunk = 32 := Nat.min_eq_right hremGe32
    have hrem_sub : BitVec.ofNat 64 rem - BitVec.ofNat 64 chunk = BitVec.ofNat 64 (rem - 32) := by
      rw [hc32]; exact ofNat64_sub_ofNat64 hremGe32 hremLt64
    have hptr_next : okmPtr + BitVec.ofNat 64 (32 * ctr) + BitVec.ofNat 64 chunk =
        okmPtr + BitVec.ofNat 64 (32 * (ctr + 1)) := by
      rw [hc32, AtomSep.atomAddr_add_off_add]; congr 1
    have hctr_next : BitVec.ofNat 64 ctr + 1#64 = BitVec.ofNat 64 (ctr + 1) := ofNat64_add1 ctr
    prog_branch_false by rw [hrem_sub]; exact ofNat64_ne_zero (Nat.sub_pos_of_lt hremGt32) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hremLt64)
    have hargs_eq :
        [Val.int .w64 (ab 0 + 592#64), Val.int .w64 (okmPtr + BitVec.ofNat 64 (32 * ctr) + BitVec.ofNat 64 chunk),
          Val.int .w64 (BitVec.ofNat 64 info.length), Val.int .w64 (BitVec.ofNat 64 rem - BitVec.ofNat 64 chunk),
          Val.int .w64 (BitVec.ofNat 64 ctr + 1#64), Val.int .w64 (ab 0 + 352#64),
          Val.int .w64 (ab 0 + 352#64), Val.int .w64 64#64] =
        ([ab 0 + 592#64, okmPtr + BitVec.ofNat 64 (32 * (ctr + 1)), BitVec.ofNat 64 info.length,
          BitVec.ofNat 64 (rem - 32), BitVec.ofNat 64 (ctr + 1), ab 0 + 352#64, ab 0 + 352#64, 64#64].map (.int .w64)) := by
      simp [hptr_next, hrem_sub, hctr_next]
    rw [hargs_eq]
    refine Entails.trans ?_ (hLoop (rem - 32) (Nat.sub_lt hremPos (by decide)) (ctr + 1) (Nat.le_add_left 1 ctr)
      (Nat.sub_pos_of_lt hremGt32) (by rw [nat_mul32_add_sub32 hremGe32, hsum]))
    dsimp only [HkdfLoopPre, HkdfHdr]
    rw [hptr_next, hc32, show 32 * ctr + 32 = 32 * (ctr + 1) by rw [Nat.mul_add, Nat.mul_one],
        Nat.add_sub_cancel]
    refine entails_bupd_ptsTo (ab 0 + 352#64) wBs 144 hwBsL (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 540#64) Tk 32 hTkL (by sep_perm) ?_
    prog_reclaim
    sep_perm

private theorem hkdf_loop_blk34 {prkTail proc pend tail : List (BitVec 8)}
    {rem ctr : Nat} {v0 : ProofLib.V4.Val}
    (hb : HkdfBnds info infoPtr okmPtr okmLen ab)
    (hpt : prkTail.length = 63) (hctr1 : 1 ≤ ctr) (hremPos : 0 < rem) (hsum : 32 * ctr + rem = okmLen)
    (hproc : proc.length % 64 = 0) (hpend : pend.length ≤ 63) (htail : pend.length + tail.length = 63)
    (heq : proc ++ pend = hkdfBlockAt F (hkdfExtractBytes F salt ikm) info (ctr - 1) ++ info)
    (hcnt : 1 + proc.length / 64 + 1 < 2 ^ 55)
    (hLoop : ∀ m < rem, ∀ ctr', 1 ≤ ctr' → 0 < m → 32 * ctr' + m = okmLen →
      HkdfLoopTarget onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
        salt ikm info prkTail okmLen ab m ctr') :
    (|==> (ptsToUninit (ab 0 + 32#64) 176 ∗ shaInv ∗
      HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
      ptsTo okmPtr .full ((hkdfToSliceUnchecked F salt ikm info okmLen).take (32 * ctr)) ∗
      ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * ctr)) rem ∗
      HkdfHdr (ab 0) infoPtr info.length okmLen ∗
      ptsTo (ab 0 + 208#64) .full (hkdfBs0 F salt ikm prkTail) ∗
      HmacFields352 (ab 0) pend tail (BitVec.ofNat 8 pend.length)
        ((chunks64 (hmacIpad F (hkdfExtractBytes F salt ikm) ++ proc)).foldl F sha256IV)
        (F sha256IV (hmacOpad F (hkdfExtractBytes F salt ikm))) (1 + proc.length / 64) ∗
      ptsToUninit (ab 0 + 496#64) 12 ∗
      ptsTo (ab 0 + 508#64) .full (hkdfBlockAt F (hkdfExtractBytes F salt ikm) info (ctr - 1)) ∗
      ptsToUninit (ab 0 + 540#64) 52)) ⊢
    (hkdfCtx onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen
      (hkdfXs saltPtr ikmPtr infoPtr okmPtr salt ikm info okmLen) ab).wpBlk 34
      [v0, .int .w64 (ab 0 + 592#64), .int .w64 (okmPtr + BitVec.ofNat 64 (32 * ctr)),
        .int .w64 (BitVec.ofNat 64 (min rem 32)), .int .w64 (BitVec.ofNat 64 info.length),
        .int .w64 (BitVec.ofNat 64 rem), .int .w64 (BitVec.ofNat 64 ctr),
        .int .w64 (ab 0 + 352#64), .int .w64 (ab 0 + 352#64)] := by
  have ⟨hab, hbnd, _, _, _, hokmLe⟩ := hb
  obtain ⟨_, _, ha_k⟩ := alloca592_facts hab hbnd
  set prk := hkdfExtractBytes F salt ikm
  have hctrLt : ctr < 255 := by unfold hkdfMaxOkmLen at hokmLe; omega
  have hctrByte : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 ctr) + 1#32) =
      BitVec.ofNat 8 (ctr + 1) := tr8_tr32_ofNat64_add1 ctr
  have hctr64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 ctr) + 1#32) =
      BitVec.ofNat 64 (ctr + 1) := ze64_tr32_ofNat64_add1 (by omega)
  have hpos32 : BitVec.zeroExtend 32 (BitVec.ofNat 8 pend.length) = BitVec.ofNat 32 pend.length :=
    ze32_ofNat8 (by omega)
  have hpos64 : BitVec.zeroExtend 64 (BitVec.ofNat 8 pend.length) = BitVec.ofNat 64 pend.length :=
    ze64_ofNat8 (by omega)
  prog_enter
  prog_steps_block
  prog_branch_false by exact ofNat64_sub_255_ne_zero hctrLt
  prog_enter
  prog_pure_n 1
  refine elim_bupd_wp ?_
  prog_alloca_split (ab 0 + 32#64) into [1, 175]
  rw [show ab 0 + 32#64 + 1#64 = ab 0 + 33#64 by rw [AtomSep.atomAddr_add_off_add]]
  unfold HmacFields352
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
  simp only [↓reduceDIte]
  rw [tr8_ze64_tr32, hctrByte]
  by_cases h63 : pend.length = 63
  · have htail_nil : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst htail_nil
    prog_branch_true by rw [tr32_ze64_u8, hpos32, h63]; decide
    prog_enter; prog_steps_block
    have hpos_eq64 : BitVec.zeroExtend 64 (BitVec.ofNat 8 pend.length) = 63#64 := by rw [hpos64, h63]
    rw [hpos_eq64]; simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
    unfold ptsToU8
    prog_ext_call! (hkdfExt_call_memcpy pl F shaInv .full [BitVec.ofNat 8 (ctr + 1)] 1) => _r
    · exact ⟨rfl, rfl, by decide, by have := (ha_k 415 (by decide)).1; omega,
        by have := (ha_k 32 (by decide)).1; omega⟩
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64]
    have hblk64 : (ptsTo (ab 0 + 352#64) .full pend ∗ ptsTo (ab 0 + 415#64) .full [BitVec.ofNat 8 (ctr + 1)]) =
        ptsTo (ab 0 + 352#64) .full (pend ++ [BitVec.ofNat 8 (ctr + 1)]) := by
      rw [ptsTo_append (by simp [h63]), h63, AtomSep.atomAddr_add_off_add]
    refine entails_sub (by sep_perm) (Entails.of_eq hblk64) ?_
    prog_ext_call! (hkdfExt_call_sha256 pl F shaInv (ab 0 + 416#64) (ab 0 + 352#64) .full
      ((chunks64 (hmacIpad F prk ++ proc)).foldl F sha256IV) (pend ++ [BitVec.ofNat 8 (ctr + 1)])) => _
    · exact ⟨rfl, (ha_k 416 (by decide)).2.2 (by decide), by have := (ha_k 416 (by decide)).1; omega,
        rfl, by simp [h63], by decide, by have := (ha_k 352 (by decide)).1; simp [h63]; omega⟩
    prog_steps_block
    have hcnt_eq : BitVec.ofNat 64 (1 + proc.length / 64) + 1#64 =
        BitVec.ofNat 64 (1 + (proc ++ (pend ++ [BitVec.ofNat 8 (ctr + 1)])).length / 64) := by
      have hlen : (proc ++ (pend ++ [BitVec.ofNat 8 (ctr + 1)])).length / 64 = proc.length / 64 + 1 := by simp [h63]
      rw [hlen, show 1 + (proc.length / 64 + 1) = (1 + proc.length / 64) + 1 by omega]
      exact ofNat64_add1 _
    refine Entails.trans ?_
      (hkdf_loop_blk24 (newProc := proc ++ (pend ++ [BitVec.ofNat 8 (ctr + 1)]))
        (newPend := []) (newTail := pend) (oldPos := BitVec.ofNat 8 (ctr + 1))
        hb hpt hctr1 hremPos hsum (by simp [h63]; omega) (by decide) (by simp [h63])
        (by rw [List.append_nil, ← List.append_assoc, heq]) (by simp [h63]; omega) hLoop)
    rw [foldl_hmac_append F prk proc _ hproc, hcnt_eq, ← hblk64]
    refine entails_bupd_u8_175 (ab 0) (BitVec.ofNat 8 (ctr + 1)) (by sep_perm) ?_
    unfold HmacFields352 ptsToU8 ptsToU64
    simp only [List.length_nil, BitVec.add_zero, ptsTo_nil]
    sep_perm
  · prog_branch_false by rw [tr32_ze64_u8, hpos32]; exact ofNat32_sub_63_ne_zero (by omega)
    cases tail with
    | nil => simp at htail; omega
    | cons t0 tail' =>
      rw [ptsTo_cons_split (ab 0 + 352#64) pend.length t0 tail' (by simp at htail; omega)]
      prog_enter
      rw [← hpos64]
      prog_steps_block
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
      simp only [↓reduceDIte]
      have hctr_t8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 ctr) + 1#32)) =
          BitVec.ofNat 8 (ctr + 1) := by rw [hctr64]; exact tr8_ofNat64 _
      have hnp_len : (pend ++ [BitVec.ofNat 8 (ctr + 1)]).length = pend.length + 1 := by simp
      have hnp_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pend.length)) + 1#32) =
          BitVec.ofNat 64 (pend ++ [BitVec.ofNat 8 (ctr + 1)]).length := by
        rw [hpos64, hnp_len]; exact ze64_tr32_ofNat64_add1 (by omega)
      have hmerge_np :
          (ptsTo (ab 0 + 352#64) .full pend ∗
            ptsTo (ab 0 + 352#64 + BitVec.zeroExtend 64 (BitVec.ofNat 8 pend.length)) .full
              [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 ctr) + 1#32))]) =
          ptsTo (ab 0 + 352#64) .full (pend ++ [BitVec.ofNat 8 (ctr + 1)]) := by
        rw [hpos64, hctr_t8, ptsTo_append (by simp; omega)]
      rw [hnp_bv]
      refine Entails.trans ?_
        (hkdf_loop_blk24 (newProc := proc) (newPend := pend ++ [BitVec.ofNat 8 (ctr + 1)])
          (newTail := tail') (oldPos := BitVec.ofNat 8 pend.length)
          hb hpt hctr1 hremPos hsum hproc (by simp; omega) (by simp at htail ⊢; omega)
          (by rw [← List.append_assoc, heq]) (by omega) hLoop)
      refine entails_bupd_u8_175 (ab 0) (BitVec.ofNat 8 (ctr + 1)) (by sep_perm) ?_
      unfold HmacFields352
      rw [← hmerge_np, hnp_len]
      sep_perm

private theorem hkdf_loop_blk25 {prkTail : List (BitVec 8)}
    (hb : HkdfBnds info infoPtr okmPtr okmLen ab) (hpt : prkTail.length = 63) :
    ∀ rem ctr, 1 ≤ ctr → 0 < rem → 32 * ctr + rem = okmLen →
      HkdfLoopTarget onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
        salt ikm info prkTail okmLen ab rem ctr := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem hih =>
  intro ctr hctr1 hremPos hsum
  have ⟨hab, hbnd, hnb, hnl, hob, hokmLe⟩ := hb
  obtain ⟨_, _, ha_k⟩ := alloca592_facts hab hbnd
  set prk := hkdfExtractBytes F salt ikm
  set bs0 := hkdfBs0 F salt ikm prkTail
  have hbs0L : bs0.length = 144 := length_hmacSha256Bytes (pending := []) (tail := prkTail) (by simpa using hpt)
  set prev := hkdfBlockAt F prk info (ctr - 1)
  have hprevL : prev.length = 32 := length_hkdfBlockAt F prk info (ctr - 1)
  have hchunk_bv : (if (!(32#64).ule (BitVec.ofNat 64 rem)) = true then BitVec.ofNat 64 rem else 32#64) =
      BitVec.ofNat 64 (min rem 32) := bv_min32 (by unfold hkdfMaxOkmLen at hokmLe; omega)
  dsimp only [HkdfLoopTarget, HkdfLoopPre]
  prog_enter
  prog_pure_n 5
  refine elim_bupd_wp ?_
  rw [ptsTo_split_144_b12 (ab 0 + 208#64) bs0 hbs0L]
  dsimp only [ptsTo144b12, ptsTo16]
  prog_alloca_split (ab 0 + 32#64) into [16, 16, 8, 16, 16, 8, 96]
  prog_alloca_split (ab 0 + 352#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16, 12]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block
  have hrc48 := ptsTo_tail48_rechunk (ab 0 + 64#64) bs0 hbs0L
  dsimp only [ptsTo48x16, ptsTo16] at hrc48
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hrc48
  refine entails_sub (by sep_perm) (Entails.of_eq hrc48) ?_
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.asInt]
  have hsplit400 := ptsTo_split_byte63 (ab 0 + 400#64)
    (inSt := F sha256IV (hmacIpad F prk)) (opSt := F sha256IV (hmacOpad F prk)) (n := 1) hpt
  dsimp only [ptsTo16] at hsplit400
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hsplit400
  rw [hsplit400]
  prog_steps_block
  rw [← hsplit400]
  have hm352 := ptsTo_merge_144_word128 (ab 0 + 352#64) bs0 hbs0L
  have hm208 := (ptsTo_split_144_b12 (ab 0 + 208#64) bs0 hbs0L).symm
  have hm32 := ptsTo_merge_80_word128 (ab 0 + 32#64) bs0 hbs0L
  have hbs0_64L : (bs0.drop 64).length = 80 := by simp [hbs0L]
  dsimp only [ptsTo144x16, ptsTo144b12, ptsTo16] at hm352 hm208 hm32
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm352 hm208 hm32
  refine entails_sub (by sep_perm) (Entails.of_eq (congrArg₂ (· ∗ ·) hm352 (congrArg₂ (· ∗ ·) hm208 hm32))) ?_
  rw [hmacBytes_unpack_nil (ab 0 + 352#64) hpt, ← ptsTo_merge_32_word128 (ab 0 + 508#64) prev hprevL]
  dsimp only [ptsTo32x16, ptsTo16]
  have hsplit_tail32 : ptsTo (ab 0 + 352#64) .full prkTail =
      (ptsTo16 (ab 0 + 352#64) bs0 0 ∗ ptsTo16 (ab 0 + 368#64) bs0 16 ∗
       ptsTo (ab 0 + 384#64) .full (prkTail.drop 32)) := by
    have h0 : leBytes128 (word128OfBytesLE bs0 0) = prkTail.take 16 := by
      rw [leBytes128_word128_slice (by omega)]
      simp [bs0, HmacSha256Bytes, hpt, List.take_append_of_le_length]
    have h16 : leBytes128 (word128OfBytesLE bs0 16) = (prkTail.drop 16).take 16 := by
      rw [leBytes128_word128_slice (by omega)]
      simp [bs0, HmacSha256Bytes, hpt, List.drop_append_of_le_length, List.take_append_of_le_length]
    dsimp only [ptsTo16]
    rw [h0, h16, ptsTo_split_at (ab 0 + 352#64) .full prkTail 16 (by omega) (by omega),
        ptsTo_split_at (ab 0 + 352#64 + 16#64) .full (prkTail.drop 16) 16 (by simp [hpt]) (by simp [hpt]),
        List.drop_drop]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  rw [hsplit_tail32]
  dsimp only [ptsTo16]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_enter
  unfold HkdfHdr
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.asInt]
  have hmP352 := ptsTo_merge_32_word128 (ab 0 + 352#64) prev hprevL
  have hmP508 := ptsTo_merge_32_word128 (ab 0 + 508#64) prev hprevL
  dsimp only [ptsTo32x16, ptsTo16] at hmP352 hmP508
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hmP352 hmP508
  refine entails_sub (by sep_perm) (Entails.of_eq (congrArg₂ (· ∗ ·) hmP352 hmP508)) ?_
  by_cases hinfoLt : info.length < 32
  · prog_branch_true by exact ule_32_ofNat64_false hinfoLt
    prog_enter; prog_steps_block
    have htkL : ((prkTail.drop 32).take info.length).length = info.length :=
      List.length_take_of_le (by simp [hpt]; omega)
    rw [ptsTo_split_at (ab 0 + 384#64) .full (prkTail.drop 32) info.length (by simp [hpt]; omega) (by simp [hpt])]
    unfold HkdfCallerFrame
    prog_ext_call! (hkdfExt_call_memcpy pl F shaInv dqInfo info info.length) => _r
    · exact ⟨rfl, rfl, by omega, by have := (ha_k 384 (by decide)).1; omega, hnb⟩
    prog_term
    prog_enter; prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
    rw [hchunk_bv]
    have hpiL : (prev ++ info).length = 32 + info.length := by simp [hprevL]
    have hmerge_pi : (ptsTo (ab 0 + 352#64) .full prev ∗ ptsTo (ab 0 + 384#64) .full info) =
        ptsTo (ab 0 + 352#64) .full (prev ++ info) := by
      rw [ptsTo_append (by simp [hprevL]; omega), hprevL, AtomSep.atomAddr_add_off_add]
    have htail_addr : ab 0 + 384#64 + BitVec.ofNat 64 info.length =
        ab 0 + 352#64 + BitVec.ofNat 64 (prev ++ info).length := by
      rw [hpiL, AtomSep.atomAddr_add_off_add, AtomSep.atomAddr_add_off_add, ← Nat.add_assoc]
    have hpos_b : BitVec.truncate 8 (32#32 + BitVec.truncate 32 (BitVec.ofNat 64 info.length)) =
        BitVec.ofNat 8 (prev ++ info).length := by rw [hpiL]; exact tr8_32_add_tr32_ofNat64 _
    refine Entails.trans ?_
      (hkdf_loop_blk34 (proc := []) (pend := prev ++ info) (tail := prkTail.drop (32 + info.length))
        hb hpt hctr1 hremPos hsum (by decide) (by omega) (by simp [hpt, hpiL]; omega) rfl (by decide) hih)
    refine entails_bupd_ptsTo (ab 0 + 32#64) (bs0.drop 64) 80 hbs0_64L (by sep_perm) ?_
    prog_reclaim
    unfold HkdfCallerFrame HkdfHdr HmacFields352 ptsToU8
    simp only [↓reduceDIte]
    rw [← hmerge_pi, ← htail_addr, tr8_ze64_tr32, hpos_b, show (prkTail.drop 32).drop info.length =
          prkTail.drop (32 + info.length) by rw [List.drop_drop, Nat.add_comm], foldl_hmac_ipad_nil]
    simp only [List.length_nil, Nat.zero_div, Nat.add_zero]
    sep_perm
  · have hinfoGe32 : 32 ≤ info.length := Nat.not_lt.mp hinfoLt
    prog_branch_false by exact ule_32_ofNat64_true hinfoGe32 (Nat.lt_trans hnl (by decide))
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    have hinfo32_split := ptsTo_split_at infoPtr dqInfo info 32 hinfoGe32 (by omega)
    have ht32L : (info.take 32).length = 32 := List.length_take_of_le hinfoGe32
    have hd32L : (info.drop 32).length = info.length - 32 := by simp
    have hblk32 : (ptsTo (ab 0 + 384#64) .full (prkTail.drop 32) ∗ ptsTo (ab 0 + 415#64) .full [32#8]) =
        ptsTo (ab 0 + 384#64) .full (prkTail.drop 32 ++ [32#8]) := by
      rw [ptsTo_append (by simp [hpt]), show (prkTail.drop 32).length = 31 by simp [hpt],
          AtomSep.atomAddr_add_off_add]
    have hblk32L : (prkTail.drop 32 ++ [32#8]).length = 32 := by simp [hpt]
    unfold HkdfCallerFrame; rw [hinfo32_split]
    refine entails_sub (by sep_perm) (Entails.of_eq hblk32) ?_
    prog_ext_call! (hkdfExt_call_memcpy pl F shaInv dqInfo (info.take 32) 32) => _r
    · exact ⟨rfl, ht32L, by decide, by have := (ha_k 384 (by decide)).1; omega, by omega⟩
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
    have hblk64 : (ptsTo (ab 0 + 352#64) .full prev ∗ ptsTo (ab 0 + 384#64) .full (info.take 32)) =
        ptsTo (ab 0 + 352#64) .full (prev ++ info.take 32) := by
      rw [ptsTo_append (by simp [hprevL, ht32L]), hprevL, AtomSep.atomAddr_add_off_add]
    refine entails_sub (by sep_perm) (Entails.of_eq hblk64) ?_
    prog_ext_call! (hkdfExt_call_sha256 pl F shaInv (ab 0 + 416#64) (ab 0 + 352#64) .full
      (F sha256IV (hmacIpad F prk)) (prev ++ info.take 32)) => _
    · exact ⟨rfl, (ha_k 416 (by decide)).2.2 (by decide), by have := (ha_k 416 (by decide)).1; omega,
        rfl, by simp [hprevL, ht32L], by decide, by have := (ha_k 352 (by decide)).1; simp [hprevL, ht32L]; omega⟩
    have hblk64_63_1 := ptsTo_split_at (ab 0 + 352#64) .full (prev ++ info.take 32) 63
      (by simp [hprevL, ht32L]) (by simp [hprevL, ht32L])
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hblk64_63_1
    have hdrop63_len : ((prev ++ info.take 32).drop 63).length = 1 := by simp [hprevL, ht32L]
    obtain ⟨b63, hb63⟩ : ∃ b63 : BitVec 8, (prev ++ info.take 32).drop 63 = [b63] := by
      cases h : (prev ++ info.take 32).drop 63 with
      | nil => simp [h] at hdrop63_len
      | cons x xs => cases xs with | nil => exact ⟨x, rfl⟩ | cons _ _ => simp [h] at hdrop63_len
    rw [hblk64_63_1, hb63]
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
    prog_enter; prog_steps_block
    set restInfo := info.drop 32
    have hrestL : restInfo.length = info.length - 32 := hd32L
    have hrest_sub : BitVec.ofNat 64 info.length - 32#64 = BitVec.ofNat 64 restInfo.length := by
      rw [hrestL]; exact ofNat64_sub_ofNat64 hinfoGe32 (by omega)
    have hnb_rest : BitVec.ofNat 64 restInfo.length >>> 6 = BitVec.ofNat 64 (restInfo.length / 64) :=
      lsr6_of_lt61 (by omega)
    have hfl_rest : BitVec.ofNat 64 restInfo.length &&& 0x7fffffffffffffc0#64 =
        BitVec.ofNat 64 (64 * (restInfo.length / 64)) := and_mask64_of_lt61 (by omega)
    have hrm_rest : BitVec.ofNat 64 restInfo.length &&& 0x3f#64 = BitVec.ofNat 64 (restInfo.length % 64) :=
      and_63_of_lt64 (by omega)
    set fullRest := 64 * (restInfo.length / 64)
    have hfr_le : fullRest ≤ restInfo.length := Nat.mul_div_le _ _
    have hfr_takeL : (restInfo.take fullRest).length = fullRest := List.length_take_of_le hfr_le
    have hfr_dropL : (restInfo.drop fullRest).length = restInfo.length % 64 := by simp [fullRest]; omega
    by_cases hrest64 : 64 ≤ restInfo.length
    · prog_branch_false by rw [hrest_sub, hnb_rest]; exact ofNat64_ne_zero (by omega) (by omega)
      prog_enter; prog_steps_block
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
      have hrest_split := ptsTo_split_at (infoPtr + 32#64) dqInfo restInfo fullRest hfr_le (by omega)
      rw [hrest_split]
      prog_ext_call! (hkdfExt_call_sha256 pl F shaInv (ab 0 + 416#64) (infoPtr + 32#64) dqInfo
        ((chunks64 (prev ++ info.take 32)).foldl F (F sha256IV (hmacIpad F prk))) (restInfo.take fullRest)) => _
      · exact ⟨rfl, (ha_k 416 (by decide)).2.2 (by decide), by have := (ha_k 416 (by decide)).1; omega, rfl,
          by rw [hrest_sub, hnb_rest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hfr_takeL],
          by rw [hrest_sub, hnb_rest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
          bv_add_drop_le (by decide) (by rw [hfr_takeL]; omega)⟩
      prog_term
      prog_enter; prog_steps_block
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
      have htk_rm : (((prev ++ info.take 32).take 63).take (restInfo.length % 64)).length = restInfo.length % 64 :=
        List.length_take_of_le (by simp [hprevL, ht32L]; omega)
      rw [ptsTo_split_at (ab 0 + 352#64) .full ((prev ++ info.take 32).take 63) (restInfo.length % 64)
            (by simp [hprevL, ht32L]; omega) (by simp [hprevL, ht32L]),
          hrest_sub, hfl_rest, hrm_rest]
      prog_ext_call! (hkdfExt_call_memcpy pl F shaInv dqInfo (restInfo.drop fullRest) (restInfo.length % 64)) => _r
      · exact ⟨rfl, hfr_dropL, by omega, by have := (ha_k 352 (by decide)).1; omega,
          by rw [BitVec.add_assoc, show 32#64 + BitVec.ofNat 64 fullRest = BitVec.ofNat 64 (32 + fullRest) by
               simp [BitVec.ofNat_add]]
             exact bv_add_drop_le (by omega) (by simp [fullRest, hrestL]; omega)⟩
      prog_term
      prog_enter; prog_steps_block
      simp only [↓reduceDIte, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
      rw [show ProofLib.V4.Val.decodeLE .w64
            (List.take ProofLib.V4.MemW.w64.bytes (List.drop 0 (leBytes64 (Val.int .w64 2#64).as64))) =
            Val.int .w64 2#64 by decide]
      simp only [ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte]
      rw [hchunk_bv]
      set proc2 := (prev ++ info.take 32) ++ restInfo.take fullRest
      set pend2 := restInfo.drop fullRest
      have hproc2L : proc2.length = 64 + fullRest := by simp [proc2, hprevL, ht32L, hfr_takeL]; omega
      have hst2 : (chunks64 (restInfo.take fullRest)).foldl F
            ((chunks64 (prev ++ info.take 32)).foldl F (F sha256IV (hmacIpad F prk))) =
          (chunks64 (hmacIpad F prk ++ proc2)).foldl F sha256IV := by
        rw [foldl_hmac_ipad F prk (prev ++ info.take 32), foldl_hmac_append F prk _ _ (by simp [hprevL, ht32L])]
      have hcnt2 : 2#64 + BitVec.ofNat 64 restInfo.length >>> 6 = BitVec.ofNat 64 (1 + proc2.length / 64) := by
        rw [hnb_rest, hproc2L, nat_64_add_mul64_div64,
          show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ofNat64_add_ofNat64, ← Nat.add_assoc]
      have hpos2 : BitVec.truncate 8 (BitVec.ofNat 64 (restInfo.length % 64)) = BitVec.ofNat 8 pend2.length := by
        rw [hfr_dropL]; exact tr8_ofNat64 _
      have hinfo_remerge : (ptsTo infoPtr dqInfo (info.take 32) ∗
          ptsTo (infoPtr + 32#64) dqInfo (restInfo.take fullRest) ∗
          ptsTo (infoPtr + 32#64 + BitVec.ofNat 64 fullRest) dqInfo pend2) = ptsTo infoPtr dqInfo info := by
        rw [← hrest_split, ← hinfo32_split]
      refine Entails.trans ?_
        (hkdf_loop_blk34 (proc := proc2) (pend := pend2)
          (tail := ((prev ++ info.take 32).take 63).drop (restInfo.length % 64))
          hb hpt hctr1 hremPos hsum (by rw [hproc2L]; simp [fullRest]) (by rw [hfr_dropL]; omega)
          (by simp [hfr_dropL, hprevL, ht32L]; omega)
          (by simp only [proc2, pend2, List.append_assoc, List.take_append_drop, restInfo, prev, prk])
          (by rw [hproc2L]; simp [fullRest]; omega) hih)
      refine entails_bupd_ptsTo (ab 0 + 32#64) (bs0.drop 64) 80 hbs0_64L (by sep_perm) ?_
      prog_reclaim
      unfold HkdfCallerFrame HkdfHdr HmacFields352 ptsToU8 ptsToU64
      rw [← hinfo_remerge, hst2, hcnt2, hpos2, hfr_dropL]
      sep_perm
    · have hdiv0 : restInfo.length / 64 = 0 := Nat.div_eq_of_lt (Nat.not_le.mp hrest64)
      have hmod_eq : restInfo.length % 64 = restInfo.length := Nat.mod_eq_of_lt (Nat.not_le.mp hrest64)
      prog_branch_true by rw [hrest_sub, hnb_rest, hdiv0]; decide
      prog_enter; prog_steps_block
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
      have htk_r : (((prev ++ info.take 32).take 63).take restInfo.length).length = restInfo.length :=
        List.length_take_of_le (by simp [hprevL, ht32L]; omega)
      rw [ptsTo_split_at (ab 0 + 352#64) .full ((prev ++ info.take 32).take 63) restInfo.length
            (by simp [hprevL, ht32L]; omega) (by simp [hprevL, ht32L]),
          hrest_sub, hfl_rest, hrm_rest, hmod_eq]
      simp only [fullRest, hdiv0, Nat.mul_zero]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      prog_ext_call! (hkdfExt_call_memcpy pl F shaInv dqInfo restInfo restInfo.length) => _r
      · exact ⟨rfl, rfl, by omega, by have := (ha_k 352 (by decide)).1; omega, bv_add_drop_le (by decide) (by omega)⟩
      prog_term
      prog_enter; prog_steps_block
      simp only [↓reduceDIte]
      rw [hchunk_bv]
      set proc3 := prev ++ info.take 32
      have hproc3L : proc3.length = 64 := by simp [proc3, hprevL, ht32L]
      have hpos3 : BitVec.truncate 8 (BitVec.ofNat 64 restInfo.length) = BitVec.ofNat 8 restInfo.length :=
        tr8_ofNat64 _
      refine Entails.trans ?_
        (hkdf_loop_blk34 (proc := proc3) (pend := restInfo)
          (tail := ((prev ++ info.take 32).take 63).drop restInfo.length)
          hb hpt hctr1 hremPos hsum (by rw [hproc3L]) (by omega) (by simp [hprevL, ht32L]; omega)
          (by simp only [proc3, List.append_assoc, List.take_append_drop, restInfo, prev, prk])
          (by rw [hproc3L]; decide) hih)
      refine entails_bupd_ptsTo (ab 0 + 32#64) (bs0.drop 64) 80 hbs0_64L (by sep_perm) ?_
      prog_reclaim
      unfold HkdfCallerFrame HkdfHdr HmacFields352 ptsToU8 ptsToU64
      rw [hinfo32_split, foldl_hmac_ipad F prk proc3, hpos3,
          show BitVec.ofNat 64 (1 + proc3.length / 64) = 2#64 by rw [hproc3L]]
      sep_perm

/-! ## 5b. Block-0 `T(1)` Finalize & Counter Append (Blocks 21, 14, 20, 12–19) -/

private theorem hkdf_blk21 {prkTail newProc newPend newTail : List (BitVec 8)}
    {oldPos : BitVec 8}
    (hb : HkdfBnds info infoPtr okmPtr okmLen ab)
    (hge1 : 1 ≤ okmLen) (hpt : prkTail.length = 63)
    (hproc : newProc.length % 64 = 0) (hpend : newPend.length ≤ 63)
    (htail : newPend.length + newTail.length = 63) (heq : newProc ++ newPend = info ++ [1#8])
    (hcnt : 1 + newProc.length / 64 < 2 ^ 55) :
    (|==> (ptsToUninit (ab 0 + 32#64) 176 ∗ shaInv ∗
      HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
      ptsToUninit okmPtr okmLen ∗
      HkdfHdr (ab 0) infoPtr info.length okmLen ∗
      ptsTo (ab 0 + 208#64) .full (hkdfBs0 F salt ikm prkTail) ∗
      HmacFields352 (ab 0) newPend newTail oldPos
        ((chunks64 (hmacIpad F (hkdfExtractBytes F salt ikm) ++ newProc)).foldl F sha256IV)
        (F sha256IV (hmacOpad F (hkdfExtractBytes F salt ikm))) (1 + newProc.length / 64) ∗
      ptsToUninit (ab 0 + 496#64) 96)) ⊢
    (hkdfCtx onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen
      (hkdfXs saltPtr ikmPtr infoPtr okmPtr salt ikm info okmLen) ab).wpBlk 21
      ([ab 0 + 592#64, okmPtr, BitVec.ofNat 64 (min okmLen 32), BitVec.ofNat 64 info.length,
        BitVec.ofNat 64 (okmLen - min okmLen 32), ab 0 + 352#64, BitVec.ofNat 64 newPend.length].map (.int .w64)) := by
  have ⟨hab, hbnd, _, _, hob, hokmLe⟩ := hb
  obtain ⟨_, _, ha_k⟩ := alloca592_facts hab hbnd
  set prk := hkdfExtractBytes F salt ikm
  set bs0 := hkdfBs0 F salt ikm prkTail
  have hbs0L : bs0.length = 144 := length_hmacSha256Bytes (pending := []) (tail := prkTail) (by simpa using hpt)
  set wBs := HmacSha256Bytes newPend newTail
    ((chunks64 (hmacIpad F prk ++ newProc)).foldl F sha256IV)
    (1 + newProc.length / 64) (F sha256IV (hmacOpad F prk))
  have hwBsL : wBs.length = 144 := length_hmacSha256Bytes htail
  set chunk1 := min okmLen 32
  prog_enter
  prog_pure_n 1
  refine elim_bupd_wp ?_
  have ht48 := hmacTail48_rechunk (ab 0 + 352#64) (pend := newPend) (tail := newTail)
    (inSt := (chunks64 (hmacIpad F prk ++ newProc)).foldl F sha256IV)
    (opSt := F sha256IV (hmacOpad F prk)) (n := 1 + newProc.length / 64) htail
  dsimp only [ptsTo48x16, ptsTo16] at ht48
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at ht48
  refine entails_sub (by unfold HmacFields352; sep_perm) (Entails.of_eq ht48) ?_
  prog_alloca_split (ab 0 + 32#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16, 32]
  prog_alloca_split (ab 0 + 496#64) into [12, 16, 16, 32, 20]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block
  have hh96 := hmacHead96_rechunk (ab 0 + 352#64) (pend := newPend) (tail := newTail)
    (inSt := (chunks64 (hmacIpad F prk ++ newProc)).foldl F sha256IV)
    (opSt := F sha256IV (hmacOpad F prk)) (n := 1 + newProc.length / 64) htail
  dsimp only [ptsTo96x16, ptsTo16] at hh96
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hh96
  refine entails_sub (by sep_perm) (Entails.of_eq hh96) ?_
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.asInt]
  have hm32 := ptsTo_merge_144_word128 (ab 0 + 32#64) wBs hwBsL
  dsimp only [ptsTo144x16, ptsTo16] at hm32
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm32
  refine entails_sub (by sep_perm) (Entails.of_eq hm32) ?_
  prog_ext_call! (hkdfExt_call_hmacFin pl F shaInv (ab 0 + 540#64) (ab 0 + 32#64) prk newProc newPend newTail) => _r
  · exact ⟨rfl, rfl, by have := (ha_k 540 (by decide)).1; omega, (ha_k 32 (by decide)).2.1 (by decide),
      by have := (ha_k 32 (by decide)).1; omega, hproc, hpend, htail, hcnt⟩
  rw [heq]
  set T0 := hmacWith F prk (info ++ [1#8])
  have hT0L : T0.length = 32 := length_hmacWith F prk (info ++ [1#8])
  have hT0_eq : T0 = hkdfBlockAt F prk info 0 := rfl
  prog_steps_block
  have hc1_le32 : chunk1 ≤ 32 := Nat.min_le_right _ _
  have hc1_leOkm : chunk1 ≤ okmLen := Nat.min_le_left _ _
  have hT0_split := ptsTo_split_at (ab 0 + 540#64) .full T0 chunk1 (by omega) (by omega)
  have hokm_split : ptsToUninit okmPtr okmLen =
      (ptsToUninit okmPtr chunk1 ∗ ptsToUninit (okmPtr + BitVec.ofNat 64 chunk1) (okmLen - chunk1)) := by
    conv_lhs => rw [show okmLen = chunk1 + (okmLen - chunk1) by omega]
    exact ptsToUninit_add (by omega)
  rw [hT0_split, hokm_split]
  prog_ext_call! (hkdfExt_call_memcpy pl F shaInv .full (T0.take chunk1) chunk1) => _r
  · exact ⟨rfl, List.length_take_of_le (by omega), by omega, by omega, by have := (ha_k 540 (by decide)).1; omega⟩
  have hT0_2x16 : (ptsTo (ab 0 + 540#64) .full (T0.take chunk1) ∗
      ptsTo (ab 0 + 540#64 + BitVec.ofNat 64 chunk1) .full (T0.drop chunk1)) =
      (ptsTo (ab 0 + 540#64) .full (leBytes128 (word128OfBytesLE T0 0)) ∗
       ptsTo (ab 0 + 556#64) .full (leBytes128 (word128OfBytesLE T0 16))) := by
    rw [← hT0_split, ← ptsTo_merge_32_word128 (ab 0 + 540#64) T0 hT0L]
    dsimp only [ptsTo32x16, ptsTo16]
    rw [AtomSep.atomAddr_add_off_add]
  refine entails_sub (by sep_perm) (Entails.of_eq hT0_2x16) ?_
  unfold HkdfHdr
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  have hm352 := ptsTo_merge_144_word128 (ab 0 + 352#64) wBs hwBsL
  have hm508 := ptsTo_merge_32_word128 (ab 0 + 508#64) T0 hT0L
  have hm540 := ptsTo_merge_32_word128 (ab 0 + 540#64) T0 hT0L
  dsimp only [ptsTo144x16, ptsTo32x16, ptsTo16] at hm352 hm508 hm540
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm352 hm508 hm540
  refine entails_sub (by sep_perm) (Entails.of_eq (congrArg₂ (· ∗ ·) hm352 (congrArg₂ (· ∗ ·) hm508 hm540))) ?_
  by_cases hdone : okmLen ≤ 32
  · have hrem0 : okmLen - chunk1 = 0 := by simp [chunk1]; omega
    prog_branch_true by rw [hrem0]; decide
    refine Entails.trans ?_ (hkdf_blk11 hbnd)
    have hokm_eq : T0.take chunk1 = hkdfToSliceUnchecked F salt ikm info okmLen := by
      rw [hkdfToSliceUnchecked_eq_expandTail, KdfExpandPure.hkdfExpandTail_pos F prk info 0 (by omega),
          show min okmLen 32 = chunk1 from rfl, hrem0, KdfExpandPure.hkdfExpandTail_zero, List.append_nil, hT0_eq]
    rw [hokm_eq, hrem0, ptsToUninit_zero]
    refine entails_bupd_ptsTo (ab 0 + 208#64) bs0 144 hbs0L (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 352#64) wBs 144 hwBsL (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 508#64) T0 32 hT0L (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 540#64) T0 32 hT0L (by sep_perm) ?_
    prog_reclaim
    sep_perm
  · have hremPos : 0 < okmLen - chunk1 := by simp [chunk1]; omega
    prog_branch_false by
      rw [beq_eq_false_iff_ne]; intro h0; have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold hkdfMaxOkmLen at hokmLe; omega)] at ht; simp at ht; omega
    prog_enter; prog_steps_block
    have hc1_32 : chunk1 = 32 := Nat.min_eq_right (by omega)
    rw [hc1_32]
    refine Entails.trans ?_ (hkdf_loop_blk25 hb hpt (okmLen - 32) 1 (by decide) (by omega) (by omega))
    have hokm_take32 : T0.take 32 = (hkdfToSliceUnchecked F salt ikm info okmLen).take 32 := by
      rw [hkdfToSliceUnchecked_eq_expandTail, KdfExpandPure.hkdfExpandTail_pos F prk info 0 (by omega),
          show min okmLen 32 = 32 by omega, hT0_eq,
          List.take_append_of_le_length (by rw [List.length_take, length_hkdfBlockAt]; omega),
          List.take_take, Nat.min_self]
    dsimp only [HkdfLoopPre, HkdfHdr]
    refine entails_bupd_ptsTo (ab 0 + 352#64) wBs 144 hwBsL (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 540#64) T0 32 hT0L (by sep_perm) ?_
    prog_reclaim
    rw [← hokm_take32]
    sep_perm

private theorem hkdf_blk14 {prkTail proc pend tail : List (BitVec 8)}
    (hb : HkdfBnds info infoPtr okmPtr okmLen ab)
    (hge1 : 1 ≤ okmLen) (hpt : prkTail.length = 63)
    (hproc : proc.length % 64 = 0) (hpendLt : pend.length < 63)
    (htail : pend.length + tail.length = 63) (heq : proc ++ pend = info)
    (hcnt : 1 + proc.length / 64 < 2 ^ 55) :
    (|==> (ptsToUninit (ab 0 + 33#64) 175 ∗ shaInv ∗
      HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
      ptsToUninit okmPtr okmLen ∗
      HkdfHdr (ab 0) infoPtr info.length okmLen ∗
      ptsToU8 (ab 0 + 32#64) .full 1#8 ∗
      ptsTo (ab 0 + 208#64) .full (hkdfBs0 F salt ikm prkTail) ∗
      HmacFields352 (ab 0) pend tail (BitVec.ofNat 8 pend.length)
        ((chunks64 (hmacIpad F (hkdfExtractBytes F salt ikm) ++ proc)).foldl F sha256IV)
        (F sha256IV (hmacOpad F (hkdfExtractBytes F salt ikm))) (1 + proc.length / 64) ∗
      ptsToUninit (ab 0 + 496#64) 96)) ⊢
    (hkdfCtx onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen
      (hkdfXs saltPtr ikmPtr infoPtr okmPtr salt ikm info okmLen) ab).wpBlk 14
      ([ab 0 + 592#64, okmPtr, BitVec.ofNat 64 (min okmLen 32), BitVec.ofNat 64 info.length,
        BitVec.ofNat 64 (okmLen - min okmLen 32), ab 0 + 352#64, BitVec.ofNat 64 pend.length, 1#64].map (.int .w64)) := by
  prog_enter
  prog_pure_n 4
  refine elim_bupd_wp ?_
  cases tail with
  | nil => simp at htail; omega
  | cons t0 tail' =>
    unfold HmacFields352
    rw [ptsTo_cons_split (ab 0 + 352#64) pend.length t0 tail' (by simp at htail; omega)]
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
    simp only [↓reduceDIte]
    have hlen1 : (pend ++ [1#8]).length = pend.length + 1 := by simp
    have hbv_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pend.length) + 1#32) =
        BitVec.ofNat 64 (pend ++ [1#8]).length := by rw [hlen1]; exact ze64_tr32_ofNat64_add1 (by omega)
    have hmerge_pend :
        (ptsTo (ab 0 + 352#64) .full pend ∗
          ptsTo (ab 0 + 352#64 + BitVec.ofNat 64 pend.length) .full [BitVec.truncate 8 1#64]) =
        ptsTo (ab 0 + 352#64) .full (pend ++ [1#8]) := by rw [ptsTo_append (by simp; omega)]; rfl
    rw [hbv_eq]
    refine Entails.trans ?_
      (hkdf_blk21 (newProc := proc) (newPend := pend ++ [1#8]) (newTail := tail')
        (oldPos := BitVec.ofNat 8 pend.length)
        hb hge1 hpt hproc (by simp; omega) (by simp at htail ⊢; omega) (by rw [← List.append_assoc, heq]) hcnt)
    refine entails_bupd_u8_175 (ab 0) 1#8 (by unfold ptsToU8; sep_perm) ?_
    unfold HmacFields352
    rw [← hmerge_pend, hlen1]
    sep_perm

private theorem hkdf_blk20 {prkTail proc pend : List (BitVec 8)}
    (hb : HkdfBnds info infoPtr okmPtr okmLen ab)
    (hge1 : 1 ≤ okmLen) (hpt : prkTail.length = 63)
    (hproc : proc.length % 64 = 0) (hpend63 : pend.length = 63) (heq : proc ++ pend = info)
    (hcnt : 1 + proc.length / 64 < 2 ^ 55) :
    (|==> (ptsToUninit (ab 0 + 33#64) 175 ∗ shaInv ∗
      HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
      ptsToUninit okmPtr okmLen ∗
      HkdfHdr (ab 0) infoPtr info.length okmLen ∗
      ptsToU8 (ab 0 + 32#64) .full 1#8 ∗
      ptsTo (ab 0 + 208#64) .full (hkdfBs0 F salt ikm prkTail) ∗
      ptsTo (ab 0 + 352#64) .full pend ∗ ptsToU8 (ab 0 + 415#64) .full 63#8 ∗
      ptsTo (ab 0 + 416#64) .full
        (shaStateBytes ((chunks64 (hmacIpad F (hkdfExtractBytes F salt ikm) ++ proc)).foldl F sha256IV)) ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 (1 + proc.length / 64)) ∗
      ptsTo (ab 0 + 456#64) .full (shaStateBytes (F sha256IV (hmacOpad F (hkdfExtractBytes F salt ikm)))) ∗
      ptsToU64 (ab 0 + 488#64) .full 1#64 ∗ ptsToUninit (ab 0 + 496#64) 96)) ⊢
    (hkdfCtx onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen
      (hkdfXs saltPtr ikmPtr infoPtr okmPtr salt ikm info okmLen) ab).wpBlk 20
      ([ab 0 + 592#64, okmPtr, BitVec.ofNat 64 (min okmLen 32), BitVec.ofNat 64 info.length,
        BitVec.ofNat 64 (okmLen - min okmLen 32), ab 0 + 352#64, 63#64].map (.int .w64)) := by
  have ⟨hab, hbnd, _, hnl, _, _⟩ := hb
  obtain ⟨_, _, ha_k⟩ := alloca592_facts hab hbnd
  set prk := hkdfExtractBytes F salt ikm
  prog_enter
  prog_pure_n 7
  refine elim_bupd_wp ?_
  unfold ptsToU8
  prog_ext_call! (hkdfExt_call_memcpy pl F shaInv .full [1#8] 1) => _r
  · exact ⟨rfl, rfl, by decide, by have := (ha_k 415 (by decide)).1; omega,
      by have := (ha_k 32 (by decide)).1; omega⟩
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64]
  have hblk64 : (ptsTo (ab 0 + 352#64) .full pend ∗ ptsTo (ab 0 + 415#64) .full [1#8]) =
      ptsTo (ab 0 + 352#64) .full (pend ++ [1#8]) := by
    rw [ptsTo_append (by simp [hpend63]), hpend63, AtomSep.atomAddr_add_off_add]
  refine entails_sub (by sep_perm) (Entails.of_eq hblk64) ?_
  prog_ext_call! (hkdfExt_call_sha256 pl F shaInv (ab 0 + 416#64) (ab 0 + 352#64) .full
    ((chunks64 (hmacIpad F prk ++ proc)).foldl F sha256IV) (pend ++ [1#8])) => _
  · exact ⟨rfl, (ha_k 416 (by decide)).2.2 (by decide), by have := (ha_k 416 (by decide)).1; omega,
      rfl, by simp [hpend63], by decide, by have := (ha_k 352 (by decide)).1; simp [hpend63]; omega⟩
  prog_steps_block
  have hplen : proc.length < 2 ^ 60 := by have hl := congrArg List.length heq; simp at hl; omega
  have hcnt_eq : BitVec.ofNat 64 (1 + proc.length / 64) + 1#64 =
      BitVec.ofNat 64 (1 + (proc ++ (pend ++ [1#8])).length / 64) := by
    simp only [List.length_append, hpend63, List.length_singleton]
    rw [show (proc.length + 64) / 64 = proc.length / 64 + 1 by omega, ← Nat.add_assoc]; simp [BitVec.ofNat_add]
  refine Entails.trans ?_
    (hkdf_blk21 (newProc := proc ++ (pend ++ [1#8])) (newPend := []) (newTail := pend) (oldPos := 1#8)
      hb hge1 hpt (by simp [hpend63]; omega) (by decide) (by simp [hpend63])
      (by rw [← List.append_assoc, heq, List.append_nil]) (by simp [hpend63]; omega))
  rw [foldl_hmac_append F prk proc _ hproc, hcnt_eq, ← hblk64]
  refine entails_bupd_u8_175 (ab 0) 1#8 (by sep_perm) ?_
  unfold HmacFields352 ptsToU8 ptsToU64
  simp only [List.length_nil, BitVec.add_zero, ptsTo_nil]
  sep_perm

private theorem hkdf_blk12 {prkTail : List (BitVec 8)}
    (hb : HkdfBnds info infoPtr okmPtr okmLen ab) (hge1 : 1 ≤ okmLen) (hpt : prkTail.length = 63) :
    (|==> (ptsToUninit (ab 0 + 32#64) 176 ∗ ptsToUninit (ab 0 + 352#64) 240 ∗ shaInv ∗
      HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
      ptsToUninit okmPtr okmLen ∗
      ptsToU64 (ab 0) .full (BitVec.ofNat 64 okmLen) ∗
      ptsToU64 (ab 0 + 8#64) .full infoPtr ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 info.length) ∗
      ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsTo (ab 0 + 208#64) .full (hkdfBs0 F salt ikm prkTail))) ⊢
    (hkdfCtx onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen
      (hkdfXs saltPtr ikmPtr infoPtr okmPtr salt ikm info okmLen) ab).wpBlk 12
      ([ab 0 + 592#64, okmPtr, BitVec.ofNat 64 info.length, ab 0 + 208#64].map (.int .w64)) := by
  have ⟨hab, hbnd, hnb, hnl, _, hokmLe⟩ := hb
  obtain ⟨_, _, ha_k⟩ := alloca592_facts hab hbnd
  set prk := hkdfExtractBytes F salt ikm
  set bs0 := hkdfBs0 F salt ikm prkTail
  have hbs0L : bs0.length = 144 := length_hmacSha256Bytes (pending := []) (tail := prkTail) (by simpa using hpt)
  have hc1_bv : (if (!(32#64).ule (BitVec.ofNat 64 okmLen)) = true then BitVec.ofNat 64 okmLen else 32#64) =
      BitVec.ofNat 64 (min okmLen 32) := bv_min32 (by unfold hkdfMaxOkmLen at hokmLe; omega)
  have hrem1_bv : BitVec.ofNat 64 okmLen - BitVec.ofNat 64 (min okmLen 32) =
      BitVec.ofNat 64 (okmLen - min okmLen 32) := bv_sub_min32 (by unfold hkdfMaxOkmLen at hokmLe; omega)
  prog_enter
  prog_pure_n 1
  refine elim_bupd_wp ?_
  rw [ptsTo_split_144_b12 (ab 0 + 208#64) bs0 hbs0L]
  dsimp only [ptsTo144b12, ptsTo16]
  prog_alloca_split (ab 0 + 32#64) into [16, 16, 8, 16, 16, 8, 96]
  prog_alloca_split (ab 0 + 352#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16, 96]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block
  have hrc40 := ptsTo_tail40_rechunk (ab 0 + 64#64) bs0 hbs0L
  dsimp only [ptsTo16] at hrc40
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hrc40
  refine entails_sub (by sep_perm) (Entails.of_eq hrc40) ?_
  prog_steps_block
  have hmg16 := ptsTo_head16_merge (ab 0 + 64#64) bs0 hbs0L
  dsimp only [ptsTo16] at hmg16
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hmg16
  refine entails_sub (by sep_perm) (Entails.of_eq hmg16) ?_
  prog_steps_block
  have hsplit400 := ptsTo_split_byte63 (ab 0 + 400#64)
    (inSt := F sha256IV (hmacIpad F prk)) (opSt := F sha256IV (hmacOpad F prk)) (n := 1) hpt
  dsimp only [ptsTo16] at hsplit400
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hsplit400
  rw [hsplit400]
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.asInt]
  rw [← hsplit400]
  have hm352 := ptsTo_merge_144_word128 (ab 0 + 352#64) bs0 hbs0L
  have hm208 := (ptsTo_split_144_b12 (ab 0 + 208#64) bs0 hbs0L).symm
  dsimp only [ptsTo144x16, ptsTo144b12, ptsTo16] at hm352 hm208
  have hsplit32 := ptsTo_split_at (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE bs0 64)) 1
    (by simp [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length])
  have hdrop1L : ((leBytes128 (word128OfBytesLE bs0 64)).drop 1).length = 15 := by
    simp [AtomSep.Pure.leBytes128_length]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm352 hm208 hsplit32
  refine entails_sub (by sep_perm) (Entails.of_eq (congrArg₂ (· ∗ ·) hm352 hm208)) ?_
  rw [hmacBytes_unpack_nil (ab 0 + 352#64) hpt, hsplit32]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  by_cases hinfo : 64 ≤ info.length
  · prog_branch_true by exact ule_64_ofNat64_true hinfo (by omega)
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    have hnb_info : BitVec.ofNat 64 info.length >>> 6 = BitVec.ofNat 64 (info.length / 64) := lsr6_of_lt61 (by omega)
    have hfl : BitVec.ofNat 64 info.length &&& 0x7fffffffffffffc0#64 =
        BitVec.ofNat 64 (64 * (info.length / 64)) := and_mask64_of_lt61 (by omega)
    have hrm : BitVec.ofNat 64 info.length &&& 0x3f#64 = BitVec.ofNat 64 (info.length % 64) := and_63_of_lt64 (by omega)
    prog_branch_false by rw [hnb_info]; exact ofNat64_ne_zero (by omega) (by omega)
    prog_enter; prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
    set fullLen := 64 * (info.length / 64)
    have hfl_le : fullLen ≤ info.length := Nat.mul_div_le _ _
    have htakeL : (info.take fullLen).length = fullLen := List.length_take_of_le hfl_le
    have hdropL : (info.drop fullLen).length = info.length % 64 := by simp [fullLen]; omega
    have hinfo_split := ptsTo_split_at infoPtr dqInfo info fullLen hfl_le (by omega)
    unfold HkdfCallerFrame; rw [hinfo_split]
    prog_ext_call! (hkdfExt_call_sha256 pl F shaInv (ab 0 + 416#64) infoPtr dqInfo
      (F sha256IV (hmacIpad F prk)) (info.take fullLen)) => _
    · exact ⟨rfl, (ha_k 416 (by decide)).2.2 (by decide), by have := (ha_k 416 (by decide)).1; omega, rfl,
        by rw [hnb_info, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), htakeL],
        by rw [hnb_info, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, by omega⟩
    prog_term
    prog_enter; prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
    have htk_rm : (prkTail.take (info.length % 64)).length = info.length % 64 := List.length_take_of_le (by omega)
    rw [ptsTo_split_at (ab 0 + 352#64) .full prkTail (info.length % 64) (by omega) (by omega), hfl, hrm]
    prog_ext_call! (hkdfExt_call_memcpy pl F shaInv dqInfo (info.drop fullLen) (info.length % 64)) => _r
    · exact ⟨rfl, hdropL, by omega, by have := (ha_k 352 (by decide)).1; omega,
        bv_add_drop_le (by omega) (by simp [fullLen]; omega)⟩
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
    simp only [↓reduceDIte]
    have hpos8 : BitVec.truncate 8 (BitVec.ofNat 64 (info.length % 64)) = BitVec.ofNat 8 (info.length % 64) :=
      tr8_ofNat64 _
    have hpos32 : BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 (info.length % 64))) =
        BitVec.ofNat 32 (info.length % 64) := by rw [hpos8]; exact ze32_ofNat8 (by omega)
    have hpos64 : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 (info.length % 64)))) =
        BitVec.ofNat 64 (info.drop fullLen).length := by rw [hpos32, hdropL]; exact ze64_ofNat32 (by omega)
    have hcnt_eq : (1#64 + BitVec.ofNat 64 info.length >>> 6) =
        BitVec.ofNat 64 (1 + (info.take fullLen).length / 64) := by
      rw [hnb_info, htakeL, show fullLen / 64 = info.length / 64 by simp [fullLen]]; simp [BitVec.ofNat_add]
    by_cases h63 : info.length % 64 = 63
    · prog_branch_false by rw [tr32_ze64_u8, hpos32, h63]; decide
      rw [hc1_bv, hrem1_bv, tr32_ze64_u8, hpos64, hdropL, h63]
      refine Entails.trans ?_
        (hkdf_blk20 (proc := info.take fullLen) (pend := info.drop fullLen) hb hge1 hpt
          (by rw [htakeL]; exact Nat.mul_mod_right _ _) (by rw [hdropL, h63]) (List.take_append_drop _ _)
          (by rw [htakeL]; simp [fullLen]; omega))
      refine entails_bupd_bs0_175 (ab 0) bs0 (by sep_perm) ?_
      unfold HkdfCallerFrame HkdfHdr ptsToU8 ptsToU64
      rw [hinfo_split, foldl_hmac_ipad F prk (info.take fullLen), hcnt_eq,
          show BitVec.truncate 8 63#64 = 63#8 by decide,
          show prkTail.drop 63 = [] by rw [List.drop_eq_nil_of_le (by omega)], ptsTo_nil]
      sep_perm
    · prog_branch_true by
        rw [tr32_ze64_u8, hpos32, Bool.not_eq_true']; exact ofNat32_sub_63_ne_zero (by omega)
      rw [hc1_bv, hrem1_bv, tr32_ze64_u8, hpos64]
      refine Entails.trans ?_
        (hkdf_blk14 (proc := info.take fullLen) (pend := info.drop fullLen) (tail := prkTail.drop (info.length % 64))
          hb hge1 hpt (by rw [htakeL]; exact Nat.mul_mod_right _ _) (by rw [hdropL]; omega)
          (by rw [hdropL]; simp [hpt]; omega) (List.take_append_drop _ _) (by rw [htakeL]; simp [fullLen]; omega))
      refine entails_bupd_bs0_175 (ab 0) bs0 (by sep_perm) ?_
      unfold HkdfCallerFrame HkdfHdr HmacFields352 ptsToU8 ptsToU64
      rw [hinfo_split, foldl_hmac_ipad F prk (info.take fullLen), hcnt_eq, hpos8, hdropL]
      sep_perm
  · prog_branch_false by exact ule_64_ofNat64_false (by omega)
    prog_enter; prog_steps_block
    have htk_i : (prkTail.take info.length).length = info.length := List.length_take_of_le (by omega)
    rw [ptsTo_split_at (ab 0 + 352#64) .full prkTail info.length (by omega) (by omega)]
    unfold HkdfCallerFrame
    prog_ext_call! (hkdfExt_call_memcpy pl F shaInv dqInfo info info.length) => _r
    · exact ⟨rfl, rfl, by omega, by have := (ha_k 352 (by decide)).1; omega, hnb⟩
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
    simp only [↓reduceDIte]
    have hpos32 : BitVec.truncate 32 (BitVec.ofNat 64 info.length) = BitVec.ofNat 32 info.length :=
      tr32_ofNat64 _
    have hpos64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 info.length)) =
        BitVec.ofNat 64 info.length := by rw [hpos32]; exact ze64_ofNat32 (by omega)
    have hpos8 : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 info.length)) =
        BitVec.ofNat 8 info.length := tr8_tr32_ofNat64 _
    by_cases h63 : info.length = 63
    · prog_branch_true by rw [hpos32, h63]; decide
      rw [hc1_bv, hrem1_bv, show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 info.length)) = 63#64 by
            rw [hpos64, h63]]
      refine Entails.trans ?_
        (hkdf_blk20 (proc := []) (pend := info) hb hge1 hpt (by decide) h63 rfl (by decide))
      refine entails_bupd_bs0_175 (ab 0) bs0 (by sep_perm) ?_
      unfold HkdfCallerFrame HkdfHdr ptsToU8 ptsToU64
      rw [h63, foldl_hmac_ipad_nil, show BitVec.truncate 8 63#64 = 63#8 by decide, show prkTail.drop 63 = [] by rw [List.drop_eq_nil_of_le (by omega)], ptsTo_nil]
      simp only [List.length_nil, Nat.zero_div, Nat.add_zero]
      sep_perm
    · prog_branch_false by rw [hpos32]; exact ofNat32_sub_63_ne_zero (by omega)
      rw [hc1_bv, hrem1_bv, hpos64]
      refine Entails.trans ?_
        (hkdf_blk14 (proc := []) (pend := info) (tail := prkTail.drop info.length)
          hb hge1 hpt (by decide) (by omega) (by simp [hpt]; omega) rfl (by decide))
      refine entails_bupd_bs0_175 (ab 0) bs0 (by sep_perm) ?_
      unfold HkdfCallerFrame HkdfHdr HmacFields352 ptsToU8 ptsToU64
      rw [foldl_hmac_ipad_nil, tr8_ofNat64]
      simp only [List.length_nil, Nat.zero_div, Nat.add_zero]
      sep_perm

/-! ## 5c. Extract Finalize & PRK Base Setup (Blocks 8–9) -/

private theorem hkdf_blk8 {proc pend tail : List (BitVec 8)}
    (hb : HkdfBnds info infoPtr okmPtr okmLen ab)
    (hproc : proc.length % 64 = 0) (hpend : pend.length ≤ 63)
    (htail : pend.length + tail.length = 63) (heq : proc ++ pend = ikm)
    (hcnt : 1 + proc.length / 64 < 2 ^ 55) :
    (|==> (ptsToUninit (ab 0 + 32#64) 176 ∗ shaInv ∗
      HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
      ptsToUninit okmPtr okmLen ∗
      ptsToUninit (ab 0) 16 ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 info.length) ∗
      ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsTo (ab 0 + 208#64) .full
        (HmacSha256Bytes pend tail
          ((chunks64 (hmacIpad F salt ++ proc)).foldl F sha256IV)
          (1 + proc.length / 64) (F sha256IV (hmacOpad F salt))) ∗
      ptsToUninit (ab 0 + 352#64) 240)) ⊢
    (hkdfCtx onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen
      (hkdfXs saltPtr ikmPtr infoPtr okmPtr salt ikm info okmLen) ab).wpBlk 8
      ([ab 0 + 592#64, okmPtr, BitVec.ofNat 64 info.length, BitVec.ofNat 64 okmLen,
        infoPtr, ab 0 + 208#64].map (.int .w64)) := by
  have ⟨hab, hbnd, _, _, _, hokmLe⟩ := hb
  obtain ⟨_, _, ha_k⟩ := alloca592_facts hab hbnd
  prog_enter
  prog_pure_n 1
  refine elim_bupd_wp ?_
  set eBs := HmacSha256Bytes pend tail
    ((chunks64 (hmacIpad F salt ++ proc)).foldl F sha256IV)
    (1 + proc.length / 64) (F sha256IV (hmacOpad F salt))
  have heBsL : eBs.length = 144 := length_hmacSha256Bytes htail
  rw [← ptsTo_merge_144_word128 (ab 0 + 208#64) eBs heBsL]
  dsimp only [ptsTo144x16, ptsTo16]
  prog_alloca_split (ab 0 + 32#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16, 32]
  prog_alloca_split (ab 0 + 352#64) into [152, 3, 32, 53]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  have hm32 := ptsTo_merge_144_word128 (ab 0 + 32#64) eBs heBsL
  dsimp only [ptsTo144x16, ptsTo16] at hm32
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm32
  refine entails_sub (by sep_perm) (Entails.of_eq hm32) ?_
  prog_ext_call! (hkdfExt_call_hmacFin pl F shaInv (ab 0 + 507#64) (ab 0 + 32#64) salt proc pend tail) => _r
  · exact ⟨rfl, rfl, by have := (ha_k 507 (by decide)).1; omega, (ha_k 32 (by decide)).2.1 (by decide),
      by have := (ha_k 32 (by decide)).1; omega, hproc, hpend, htail, hcnt⟩
  rw [heq]
  set prk := hmacWith F salt ikm
  have hprkL : prk.length = 32 := length_hmacWith F salt ikm
  prog_steps_block
  prog_ext_call! (hkdfExt_call_hmacNew pl F shaInv (ab 0 + 352#64) (ab 0 + 507#64) .full prk) => _r
  · exact ⟨rfl, rfl, by simp [hprkL], (ha_k 352 (by decide)).2.1 (by decide),
      by have := (ha_k 352 (by decide)).1; omega, by have := (ha_k 507 (by decide)).1; omega, by omega⟩
  prog_steps_block
  refine entails_unpack_hmacOwn (ab 0 + 360#64) (F sha256IV (hmacIpad F prk)) (F sha256IV (hmacOpad F prk)) 1
    (by simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]; sep_perm) fun prkTail hpt => ?_
  set bs0 := HmacSha256Bytes [] prkTail (F sha256IV (hmacIpad F prk)) 1 (F sha256IV (hmacOpad F prk))
  have hbs0L : bs0.length = 144 := length_hmacSha256Bytes (pending := []) (tail := prkTail) (by simpa using hpt)
  rw [← ptsTo_merge_144_word128 (ab 0 + 360#64) bs0 hbs0L]
  dsimp only [ptsTo144x16, ptsTo16]
  have h176 : (ptsToUninit (ab 0 + 32#64) 144 ∗ ptsToUninit (ab 0 + 176#64) 32) =
      ptsToUninit (ab 0 + 32#64) 176 := by
    rw [show (176 : Nat) = 144 + 32 from rfl, ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  refine entails_sub (by sep_perm) (Entails.of_eq h176) ?_
  prog_alloca_split (ab 0) into [8, 8]
  prog_alloca_split (ab 0 + 32#64) into [32, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_branch_false by decide
  prog_enter
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  have hprkL : prk.length = 32 := length_hmacWith F salt ikm
  have hm64 := ptsTo_merge_144_word128 (ab 0 + 64#64) bs0 hbs0L
  have hm208 := ptsTo_merge_144_word128 (ab 0 + 208#64) bs0 hbs0L
  have hm360 := ptsTo_merge_144_word128 (ab 0 + 360#64) bs0 hbs0L
  dsimp only [ptsTo144x16, ptsTo16] at hm64 hm208 hm360
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm64 hm208 hm360
  refine entails_sub (by sep_perm) (Entails.of_eq (congrArg₂ (· ∗ ·) hm64 (congrArg₂ (· ∗ ·) hm208 hm360))) ?_
  by_cases hzero : okmLen = 0
  · subst hzero
    prog_branch_false by
      rw [BitVec.ule, decide_eq_false_iff_not]
      exact fun h => okmLen_zero_add_neg8161_lt (BitVec.le_def.mpr h)
    refine Entails.trans ?_ (hkdf_blk10 hbnd hokmLe)
    rw [show ptsToUninit okmPtr 0 = ptsTo okmPtr .full (hkdfToSliceUnchecked F salt ikm info 0) by
          rw [hkdfToSliceUnchecked_eq_expandTail, KdfExpandPure.hkdfExpandTail_zero, ptsToUninit_zero, ptsTo_nil]]
    unfold ptsToU64
    refine entails_bupd_u64 (ab 0 + 8#64) infoPtr (by sep_perm) ?_
    refine entails_bupd_u64 (ab 0 + 16#64) (BitVec.ofNat 64 info.length) (by sep_perm) ?_
    refine entails_bupd_u64 (ab 0 + 352#64) 0#64 (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 64#64) bs0 144 hbs0L (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 208#64) bs0 144 hbs0L (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 360#64) bs0 144 hbs0L (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 507#64) prk 32 hprkL (by sep_perm) ?_
    prog_reclaim
    sep_perm
  · have hge1 : 1 ≤ okmLen := Nat.pos_of_ne_zero hzero
    prog_branch_true by
      rw [BitVec.ule, decide_eq_true_iff]
      exact BitVec.le_def.mp (okmLen_add_neg8161_ge hge1 hokmLe)
    refine Entails.trans ?_ (hkdf_blk12 hb hge1 hpt)
    unfold ptsToU64
    refine entails_bupd_u64 (ab 0 + 352#64) 0#64 (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 64#64) bs0 144 hbs0L (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 360#64) bs0 144 hbs0L (by sep_perm) ?_
    refine entails_bupd_ptsTo (ab 0 + 507#64) prk 32 hprkL (by sep_perm) ?_
    prog_reclaim
    dsimp only [hkdfBs0]
    sep_perm

/-! ## 6. Entry & Extract Prefix (Blocks 0–7) -/

private theorem hkdf_wpFn
    (hb : HkdfBnds info infoPtr okmPtr okmLen ab)
    (hsb : saltPtr.toNat + salt.length ≤ 2 ^ 64) (hsl : salt.length < 2 ^ 60)
    (hib : ikmPtr.toNat + ikm.length ≤ 2 ^ 64) (hil : ikm.length < 2 ^ 60) :
    (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
      ptsToUninit okmPtr okmLen ∗ ptsToUninit (ab 0) 592) ⊢
    (hkdfCtx onExit pl F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen
      (hkdfXs saltPtr ikmPtr infoPtr okmPtr salt ikm info okmLen) ab).wpFn
      ((hkdfXs saltPtr ikmPtr infoPtr okmPtr salt ikm info okmLen).map (.int .w64)) := by
  have ⟨hab, hbnd, _, _, _, _⟩ := hb
  obtain ⟨_, _, ha_k⟩ := alloca592_facts hab hbnd
  prog_alloca_split (ab 0) into [16, 8, 8, 152, 24, 144, 240]
  prog_enter
  prog_steps_block
  dsimp only [hkdfCtx]
  unfold HkdfCallerFrame
  prog_ext_call! (hkdfExt_call_hmacNew pl F shaInv (ab 0 + 32#64) saltPtr dqSalt salt) => _r
  · exact ⟨rfl, rfl, rfl, (ha_k 32 (by decide)).2.1 (by decide), by have := (ha_k 32 (by decide)).1; omega, hsb, by omega⟩
  prog_steps_block
  refine entails_unpack_hmacOwn (ab 0 + 40#64) (F sha256IV (hmacIpad F salt)) (F sha256IV (hmacOpad F salt)) 1
    (by simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]; sep_perm) fun saltTail hst => ?_
  set sBs := HmacSha256Bytes [] saltTail (F sha256IV (hmacIpad F salt)) 1 (F sha256IV (hmacOpad F salt))
  have hsBsL : sBs.length = 144 := length_hmacSha256Bytes (pending := []) (tail := saltTail) (by simpa using hst)
  rw [← ptsTo_merge_144_word128 (ab 0 + 40#64) sBs hsBsL]
  dsimp only [ptsTo144x16, ptsTo16]
  prog_alloca_split (ab 0 + 208#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_branch_false by decide
  prog_enter
  prog_steps_block
  have hsplit256 := ptsTo_split_byte63 (ab 0 + 256#64)
    (inSt := F sha256IV (hmacIpad F salt)) (opSt := F sha256IV (hmacOpad F salt)) (n := 1) hst
  dsimp only [ptsTo16] at hsplit256
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hsplit256
  rw [hsplit256]
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  rw [← hsplit256]
  have hm208 := ptsTo_merge_144_word128 (ab 0 + 208#64) sBs hsBsL
  have hm40 := ptsTo_merge_144_word128 (ab 0 + 40#64) sBs hsBsL
  dsimp only [ptsTo144x16, ptsTo16] at hm208 hm40
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm208 hm40
  refine entails_sub (by sep_perm) (Entails.of_eq (congrArg₂ (· ∗ ·) hm208 hm40)) ?_
  rw [hmacBytes_unpack_nil (ab 0 + 208#64) hst]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  by_cases hikm : 64 ≤ ikm.length
  · prog_branch_true by
      rw [BitVec.ule, decide_eq_true_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    have hnb_ikm : BitVec.ofNat 64 ikm.length >>> 6 = BitVec.ofNat 64 (ikm.length / 64) := lsr6_of_lt61 (by omega)
    have hfl : BitVec.ofNat 64 ikm.length &&& 0x7fffffffffffffc0#64 =
        BitVec.ofNat 64 (64 * (ikm.length / 64)) := and_mask64_of_lt61 (by omega)
    have hrm : BitVec.ofNat 64 ikm.length &&& 0x3f#64 = BitVec.ofNat 64 (ikm.length % 64) := and_63_of_lt64 (by omega)
    prog_branch_false by
      rw [hnb_ikm, beq_eq_false_iff_ne]; intro heq
      have h0 := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; simp at h0; omega
    prog_enter; prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE]
    set fullLen := 64 * (ikm.length / 64)
    have hfl_le : fullLen ≤ ikm.length := Nat.mul_div_le _ _
    have htakeL : (ikm.take fullLen).length = fullLen := List.length_take_of_le hfl_le
    have hdropL : (ikm.drop fullLen).length = ikm.length % 64 := by simp [fullLen]; omega
    have hikm_split := ptsTo_split_at ikmPtr dqIkm ikm fullLen hfl_le (by omega)
    rw [hikm_split]
    prog_ext_call! (hkdfExt_call_sha256 pl F shaInv (ab 0 + 272#64) ikmPtr dqIkm
      (F sha256IV (hmacIpad F salt)) (ikm.take fullLen)) => _
    · exact ⟨rfl, (ha_k 272 (by decide)).2.2 (by decide), by have := (ha_k 272 (by decide)).1; omega, rfl,
        by rw [hnb_ikm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), htakeL],
        by rw [hnb_ikm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, by omega⟩
    prog_term
    prog_enter; prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE]
    have htk_rm : (saltTail.take (ikm.length % 64)).length = ikm.length % 64 := List.length_take_of_le (by omega)
    rw [ptsTo_split_at (ab 0 + 208#64) .full saltTail (ikm.length % 64) (by omega) (by omega), hfl, hrm]
    prog_ext_call! (hkdfExt_call_memcpy pl F shaInv dqIkm (ikm.drop fullLen) (ikm.length % 64)) => _r
    · exact ⟨rfl, hdropL, by omega, by have := (ha_k 208 (by decide)).1; omega,
        bv_add_drop_le (by omega) (by simp [fullLen]; omega)⟩
    prog_steps_block
    have hcnt_eq : (1#64 + BitVec.ofNat 64 ikm.length >>> 6) =
        BitVec.ofNat 64 (1 + (ikm.take fullLen).length / 64) := by
      rw [hnb_ikm, htakeL, show fullLen / 64 = ikm.length / 64 by simp [fullLen]]; simp [BitVec.ofNat_add]
    have hpos_eq : BitVec.truncate 8 (BitVec.ofNat 64 (ikm.length % 64)) =
        BitVec.ofNat 8 (ikm.drop fullLen).length := by rw [hdropL]; exact tr8_ofNat64 _
    have heBs_eq := hmacBytes_unpack_full (ab 0 + 208#64)
      (pend := ikm.drop fullLen) (tail := saltTail.drop (ikm.length % 64))
      (inSt := (chunks64 (hmacIpad F salt ++ ikm.take fullLen)).foldl F sha256IV)
      (n := 1 + (ikm.take fullLen).length / 64) (opSt := F sha256IV (hmacOpad F salt))
      (by rw [hdropL]; simp [hst]; omega)
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at heBs_eq
    refine Entails.trans ?_
      (hkdf_blk8 (proc := ikm.take fullLen) (pend := ikm.drop fullLen) (tail := saltTail.drop (ikm.length % 64))
        hb (by rw [htakeL]; exact Nat.mul_mod_right _ _) (by rw [hdropL]; omega)
        (by rw [hdropL]; simp [hst]; omega) (List.take_append_drop _ _) (by rw [htakeL]; simp [fullLen]; omega))
    refine entails_bupd_sBs_176 (ab 0) sBs hsBsL (by sep_perm) ?_
    unfold HkdfCallerFrame ptsToU64
    rw [heBs_eq, ← hpos_eq, hdropL, foldl_hmac_ipad F salt (ikm.take fullLen), hcnt_eq, hikm_split]
    simp only [AtomSep.atomAddr_add_off_add, ptsToU8]
    sep_perm
  · prog_branch_false by exact ule_64_ofNat64_false (by omega)
    prog_enter; prog_steps_block
    have htk_i : (saltTail.take ikm.length).length = ikm.length := List.length_take_of_le (by omega)
    rw [ptsTo_split_at (ab 0 + 208#64) .full saltTail ikm.length (by omega) (by omega)]
    prog_ext_call! (hkdfExt_call_memcpy pl F shaInv dqIkm ikm ikm.length) => _r
    · exact ⟨rfl, rfl, by omega, by have := (ha_k 208 (by decide)).1; omega, hib⟩
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt]
    simp only [↓reduceDIte]
    have heBs_eq := hmacBytes_unpack_full (ab 0 + 208#64)
      (pend := ikm) (tail := saltTail.drop ikm.length)
      (inSt := (chunks64 (hmacIpad F salt ++ [])).foldl F sha256IV)
      (n := 1 + ([] : List (BitVec 8)).length / 64) (opSt := F sha256IV (hmacOpad F salt))
      (by simp [hst]; omega)
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at heBs_eq
    have hpos_eq : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 ikm.length)) =
        BitVec.ofNat 8 ikm.length := tr8_tr32_ofNat64 _
    refine Entails.trans ?_
      (hkdf_blk8 (proc := []) (pend := ikm) (tail := saltTail.drop ikm.length)
        hb (by decide) (by omega) (by simp [hst]; omega) rfl (by decide))
    refine entails_bupd_sBs_176 (ab 0) sBs hsBsL (by sep_perm) ?_
    rw [heBs_eq, foldl_hmac_ipad_nil, ← hpos_eq]
    simp only [List.length_nil, Nat.zero_div, Nat.add_zero, AtomSep.atomAddr_add_off_add]
    unfold HkdfCallerFrame ptsToU8 ptsToU64; sep_perm

end HkdfBlocks

/-! ## 7. Top-Level `hkdf_to_slice_atom_ok` -/

/-- `0-sorry` `AbiCallOk` contract for `spqr::kdf::hkdf_to_slice` (`hkdfToSliceAtom`). -/
theorem hkdf_to_slice_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen compressStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded hkdfToSliceAtom pl)
    (hven_ns1 : pl.veneerAt hkdfToSliceAtom.id 0x44 = none) (hven_mc0 : pl.veneerAt hkdfToSliceAtom.id 0xb8 = none)
    (hven_cp0 : pl.veneerAt hkdfToSliceAtom.id 0x12c = none) (hven_mc1 : pl.veneerAt hkdfToSliceAtom.id 0x140 = none)
    (hven_fin0 : pl.veneerAt hkdfToSliceAtom.id 0x178 = none) (hven_ns2 : pl.veneerAt hkdfToSliceAtom.id 0x188 = none)
    (hven_mc_s : pl.veneerAt hkdfToSliceAtom.id 0x304 = none) (hven_cp_l : pl.veneerAt hkdfToSliceAtom.id 0x3a0 = none)
    (hven_mc_l : pl.veneerAt hkdfToSliceAtom.id 0x3b4 = none) (hven_mc_63 : pl.veneerAt hkdfToSliceAtom.id 0x3ec = none)
    (hven_cp_63 : pl.veneerAt hkdfToSliceAtom.id 0x408 = none) (hven_fin_b0 : pl.veneerAt hkdfToSliceAtom.id 0x444 = none)
    (hven_mc_b0 : pl.veneerAt hkdfToSliceAtom.id 0x454 = none) (hven_mc_f : pl.veneerAt hkdfToSliceAtom.id 0x494 = none)
    (hven_cp_f : pl.veneerAt hkdfToSliceAtom.id 0x4b0 = none) (hven_fin : pl.veneerAt hkdfToSliceAtom.id 0x4fc = none)
    (hven_mc_o : pl.veneerAt hkdfToSliceAtom.id 0x50c = none) (hven_mc_ge : pl.veneerAt hkdfToSliceAtom.id 0x5e8 = none)
    (hven_cp_ge1 : pl.veneerAt hkdfToSliceAtom.id 0x604 = none) (hven_cp_ge2 : pl.veneerAt hkdfToSliceAtom.id 0x630 = none)
    (hven_mc_ge2 : pl.veneerAt hkdfToSliceAtom.id 0x648 = none) (hven_mc_lt : pl.veneerAt hkdfToSliceAtom.id 0x6d8 = none)
    (hven_d0 : pl.veneerAt hkdfToSliceAtom.id 0xdc = none) (hven_d1 : pl.veneerAt hkdfToSliceAtom.id 0xf8 = none)
    (hven_d2 : pl.veneerAt hkdfToSliceAtom.id 0x354 = none) (hven_d3 : pl.veneerAt hkdfToSliceAtom.id 0x370 = none)
    (hven_d4 : pl.veneerAt hkdfToSliceAtom.id 0x670 = none) (hven_d5 : pl.veneerAt hkdfToSliceAtom.id 0x690 = none)
    (hven_d6 : pl.veneerAt hkdfToSliceAtom.id 0x6ac = none)
    (hnew : ∀ (sret keyPtr : BitVec 64) (dqK : Dfrac) (key : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr hmacNewFromSliceAtom.id) ctx
        (hmacNewFromSliceSpec F shaInv sret keyPtr dqK key compressStackNeed))
    (hfin : ∀ (outPtr hmacPtr : BitVec 64) (key proc pend : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr hmacFinalizeFixedAtom.id) ctx
        (hmacFinalizeFixedSpec F shaInv outPtr hmacPtr key proc pend compressStackNeed))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (hcomp : ∀ (stPtr blkPtr : BitVec 64) (dq : Dfrac) (st : ShaState) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extSha256CompressSym) ctx
        (sha256CompressSpec F shaInv stPtr blkPtr dq st bs compressStackNeed)) :
    AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
      (hkdfToSliceSpec F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen compressStackNeed) := by
  have hVen : AtomSep.emp ⊢ AtomLiveVeneersLoaded hkdfToSliceAtom hkdfHintsDead pl := by
    refine hkdfLiveVeneers_of_none fun off hoff => ?_
    simp only [liveCallOffs, List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> assumption
  have hExt : Arm64ExtSound onExit ctx (hkdfExt pl F shaInv) (hkdfStackOf compressStackNeed) .sysv :=
    hkdfExtSound F shaInv compressStackNeed hnew hfin hmemcpy hcomp
  have hLinked : Arm64ProgLinked onExit ctx hkdfProg (hkdfExt pl F shaInv) (hkdfStackOf compressStackNeed) .sysv :=
    (arm64ProgLinked_empty hExt).add rfl fun envCtx hSym _ _ hCalls =>
      hkdf_lower_l2 compressStackNeed envCtx hSym hcode hVen hCalls
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := hkdfEntrySym) (ccId := 0) (nArgs := 8) (nRets := 1)
    hLinked rfl (by simp only [hkdfToSliceSpec, hkdfStackOf]; omega)
    (hkdfPre shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen)
    (hkdfPost F shaInv saltPtr ikmPtr infoPtr okmPtr dqSalt dqIkm dqInfo salt ikm info okmLen)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  match xs, hlen with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    dsimp only [hkdfPre, List.map]
    refine Entails.trans (Q := ⌜a0 = saltPtr ∧ a1 = BitVec.ofNat 64 salt.length ∧
        a2 = ikmPtr ∧ a3 = BitVec.ofNat 64 ikm.length ∧
        a4 = infoPtr ∧ a5 = BitVec.ofNat 64 info.length ∧
        a6 = okmPtr ∧ a7 = BitVec.ofNat 64 okmLen ∧
        saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧ salt.length < 2 ^ 60 ∧
        ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧ ikm.length < 2 ^ 60 ∧
        infoPtr.toNat + info.length ≤ 2 ^ 64 ∧ info.length < 2 ^ 60 ∧
        okmPtr.toNat + okmLen ≤ 2 ^ 64 ∧ okmLen ≤ hkdfMaxOkmLen⌝ ∗
      (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsToUninit okmPtr okmLen))
      (by unfold HkdfCallerFrame; sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, hsb, hsl, hib, hil, hnb, hnl, hob, hokmLe⟩ => ?_
    subst a0 a1 a2 a3 a4 a5 a6 a7
    prog_inline
    intro ab hab
    refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (by
      rw [hkdfL1Dead_allocas, ProofLib.Core.V5.midAllocaRes_singleton]))) ?_
    change ((shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
        ptsToUninit okmPtr okmLen) ∗
        (⌜(ab 0).toNat + 592 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 592 ∗ AtomSep.emp)) ⊢ _
    refine Entails.trans
      (Q := ⌜(ab 0).toNat + 592 ≤ 2 ^ 64⌝ ∗
        (shaInv ∗ HkdfCallerFrame saltPtr ikmPtr infoPtr dqSalt dqIkm dqInfo salt ikm info ∗
          ptsToUninit okmPtr okmLen ∗ ptsToUninit (ab 0) 592))
      (by sep_perm) (AtomSep.pure_sepConj_elim_left fun hbnd => ?_)
    exact hkdf_wpFn ⟨hab, hbnd, hnb, hnl, hob, hokmLe⟩ hsb hsl hib hil

end LibsignalBinary.Proofs.Spqr.KdfExpand
