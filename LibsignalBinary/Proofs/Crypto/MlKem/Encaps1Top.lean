/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CryptoV5MlKemEncaps1TopDecomp
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1TopSer

/-!
# Top-Level `mlkem768::incremental::encapsulate1` Contract (`Encaps1Top`)

Verifies the 28-instruction wrapper `encapsulate1Atom` (`mlkemEncaps1Sym`, `+0x00 .. +0x6c`)
via ProofLib V5 (`MidProg` + `CryptoV5MlKemEncaps1TopDecomp`), handling both the `< 64`-byte
short-header `Err` branch and the `≥ 64`-byte 128-byte stack staging shuffle +
`bl encapsulate1_serialized` path, and exports `mlkem_encaps1_ok` (`18,336` B stack) and
`mlkem_encaps1_call_ok` matching `Cli.SpqrSendExtDeps.mlkemEncaps1CallSpec mlkem768Incremental`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Top

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails SepProp emp ptsTo ptsToU8 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add pure_sepConj_elim_left
  pure_sepConj_intro_left sepConj_assoc sepConj_mono_left sepConj_mono_right
  bupd_mono bupd_frame_r bupd_trans bupd_sep_pair
)
open AtomSep.ABI.V2 (AtomVeneersLoaded CallSig FnSpecAt atomVeneersLoaded_of_relocs)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (
  Mlkem768Encaps1Terminates Shake128MatrixTerminates
  mlkem768Encaps1With toByteVec mlkem768Incremental
)
open GeneratedLean.VDec.CryptoV5MlKemEncaps1TopDecomp (
  cryptoMlKemEncaps1Top_cc cryptoMlKemEncaps1Top_ccTable
  cryptoMlKemEncaps1Top_hints cryptoMlKemEncaps1Top_l2
  cryptoMlKemEncaps1Top_lowerSoundWith
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  toByteVec_toList_of_length
)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemEncaps1Sym)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1Atom encapsulate1SerializedAtom
  Encaps1Placement Encaps1LoadedCtx ctx_encaps1
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1TopSer (
  encaps1SerTriple encaps1SerTriple_lengths mlkem768Encaps1With_eq_serTriple
  encapsulate1SerializedSpec encapsulate1_serialized_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (MlkemEncaps1OutOwn mlkemEncaps1CallSpec)
open ProofLib.V4 (SymId Val V4CallSpec)
open ProofLib.Core.V5 (MidProg wpProgCall)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx FrameChunksAbLayout aapcs64CallConv
  arm64V4Arch callConvToCallSig? readCallConvArgs
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals abiCallOk_of_wpProgCall
  arm64ProgLinked_empty arm64ProgLinked_add fnSpecAt_of_abiCallOk_gpr
  wpProgOps_call_ext_gpr1
)

/-! ## 1. Pure Byte-Slice & Specification Bridges -/

private theorem slice_take_drop_split (bs : List (BitVec 8)) (off n : Nat) :
    (bs.drop off).take (1 + n) =
      (bs.drop off).take 1 ++ (bs.drop (off + 1)).take n := by
  have h1 : (bs.drop off).take (1 + n) =
      ((bs.drop off).take (1 + n)).take 1 ++ ((bs.drop off).take (1 + n)).drop 1 :=
    (List.take_append_drop 1 _).symm
  rw [h1, List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
  simp only [show 1 + n - 1 = n by omega]

private theorem slice_merge_15_1 (bs : List (BitVec 8)) (off : Nat) :
    (bs.drop off).take 15 ++ (bs.drop (off + 15)).take 1 = (bs.drop off).take 16 := by
  have h1 : (bs.drop off).take 16 =
      ((bs.drop off).take 16).take 15 ++ ((bs.drop off).take 16).drop 15 :=
    (List.take_append_drop 15 _).symm
  rw [h1, List.take_take, Nat.min_eq_left (by decide), List.drop_take, List.drop_drop]

private theorem hdr64_reassemble (hdr64 : List (BitVec 8)) (hlen : hdr64.length = 64) :
    [hdr64[0]'(by omega)] ++
      (hdr64.drop 1).take 16 ++
      (hdr64.drop 17).take 16 ++
      (hdr64.drop 33).take 16 ++
      (hdr64.drop 49).take 15 = hdr64 := by
  have h0 : [hdr64[0]'(by omega)] = hdr64.take 1 := by
    cases hdr64 with
    | nil => simp at hlen
    | cons b tl => rfl
  have h49 : (hdr64.drop 49).take 15 = hdr64.drop 49 :=
    List.take_of_length_le (by simp [hlen])
  rw [h0, h49]
  have step : ∀ (k m : Nat), (hdr64.drop k).take m ++ hdr64.drop (k + m) = hdr64.drop k := by
    intro k m
    rw [← List.drop_drop, List.take_append_drop]
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  rw [show (49 : Nat) = 33 + 16 from rfl, step 33 16]
  rw [show (33 : Nat) = 17 + 16 from rfl, step 17 16]
  rw [show (17 : Nat) = 1 + 16 from rfl, step 1 16]
  simpa using List.take_append_drop 1 hdr64

private theorem outOwn_of_lt64 (sretPtr esPtr ssPtr : BitVec 64)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (hlt : hdr.length < 64) :
    MlkemEncaps1OutOwn sretPtr esPtr ssPtr (mlkem768Incremental.encaps1 hdr rand) =
      (ptsToU8 sretPtr .full 1#8 ∗ ptsToUninit (sretPtr + 1#64) 960 ∗
       ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32) := by
  have hnone : mlkem768Incremental.encaps1 hdr rand = none := by
    simp [mlkem768Incremental, mlkem768Encaps1With, hlt]
  rw [hnone]; rfl

private theorem outOwn_of_ge64 (sretPtr esPtr ssPtr : BitVec 64)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32)
    (hge : 64 ≤ hdr.length) :
    (ptsTo sretPtr .full ([0#8] ++ (encaps1SerTriple (hdr.take 64) rand.toList).1) ∗
     ptsTo esPtr .full (encaps1SerTriple (hdr.take 64) rand.toList).2.1 ∗
     ptsTo ssPtr .full (encaps1SerTriple (hdr.take 64) rand.toList).2.2) =
      MlkemEncaps1OutOwn sretPtr esPtr ssPtr (mlkem768Incremental.encaps1 hdr rand) := by
  have hrl : rand.toList.length = 32 := rand.2
  obtain ⟨hct1, hes, hss⟩ := encaps1SerTriple_lengths (hdr64 := hdr.take 64) hrl
  have henc : mlkem768Incremental.encaps1 hdr rand =
      some (toByteVec 960 (encaps1SerTriple (hdr.take 64) rand.toList).1,
            toByteVec 2080 (encaps1SerTriple (hdr.take 64) rand.toList).2.1,
            toByteVec 32 (encaps1SerTriple (hdr.take 64) rand.toList).2.2) := by
    unfold mlkem768Incremental; dsimp only
    rw [mlkem768Encaps1With_eq_serTriple hge hrl]; rfl
  rw [henc]
  dsimp only [MlkemEncaps1OutOwn, ptsToU8]
  rw [toByteVec_toList_of_length hct1, toByteVec_toList_of_length hes, toByteVec_toList_of_length hss,
      ptsTo_append (by simp [hct1])]
  simp only [List.length_singleton]
  rw [sepConj_assoc]

/-! ## 2. ProofLib V5 `MidProg` & External Call Linking -/

private def symSer : SymId := 0
private def symEncaps1 : SymId := 1

private def encaps1StackOf : SymId → Nat
  | 0 => 18192
  | _ => 18336

private def encaps1Prog : MidProg :=
  MidProg.add MidProg.empty symEncaps1 {
    fn := cryptoMlKemEncaps1Top_l2
    cc := 0
    abPred := FrameChunksAbLayout cryptoMlKemEncaps1Top_hints.frameSize
      cryptoMlKemEncaps1Top_hints.chunks
  }

private noncomputable def serPre
    (sretPtr randPtr esPtr ssPtr : BitVec 64) (dqRand : Dfrac)
    (hdr64 randBytes : List (BitVec 8)) (buf : BitVec 64)
    (xs : List (BitVec 64)) : SepProp :=
  ⌜xs = [sretPtr, buf, randPtr, esPtr, 2080#64, ssPtr, 32#64] ∧
    sretPtr.toNat + 961 ≤ 2 ^ 64 ∧ hdr64.length = 64 ∧ randBytes.length = 32 ∧
    Shake128MatrixTerminates (hdr64.take 32) 3⌝ ∗
  ptsToUninit sretPtr 961 ∗ ptsTo buf .full hdr64 ∗
  ptsTo randPtr dqRand randBytes ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32

private noncomputable def serPost
    (sretPtr randPtr esPtr ssPtr : BitVec 64) (dqRand : Dfrac)
    (hdr64 randBytes : List (BitVec 8)) (buf : BitVec 64)
    (_xs _rs : List (BitVec 64)) : SepProp :=
  ptsTo sretPtr .full ([0#8] ++ (encaps1SerTriple hdr64 randBytes).1) ∗
  ptsTo buf .full hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
  ptsTo esPtr .full (encaps1SerTriple hdr64 randBytes).2.1 ∗
  ptsTo ssPtr .full (encaps1SerTriple hdr64 randBytes).2.2

private noncomputable def encaps1Ext
    (pl : LinkPlacement) (sretPtr randPtr esPtr ssPtr : BitVec 64) (dqRand : Dfrac)
    (hdr64 randBytes : List (BitVec 8)) : Arm64EnvCtx where
  symAddr := fun s =>
    if s = 0 then pl.atomAddr encapsulate1SerializedAtom.id
    else pl.atomAddr encapsulate1Atom.id
  callConvs := cryptoMlKemEncaps1Top_ccTable
  calls := fun s c sp =>
    ∃ buf : BitVec 64,
      s = symSer ∧ c = 1 ∧
      sp = mkV4GprSpec 1 7 1
        (serPre sretPtr randPtr esPtr ssPtr dqRand hdr64 randBytes buf)
        (serPost sretPtr randPtr esPtr ssPtr dqRand hdr64 randBytes buf)
  callsInd := fun _ _ _ => False

private theorem encaps1Ext_sound (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : Encaps1Placement pl)
    (sretPtr randPtr esPtr ssPtr : BitVec 64) (dqRand : Dfrac)
    (hdr64 randBytes : List (BitVec 8)) :
    Arm64ExtSound onExit (Encaps1LoadedCtx pl)
      (encaps1Ext pl sretPtr randPtr esPtr ssPtr dqRand hdr64 randBytes)
      encaps1StackOf .sysv := by
  intro s cId cc sig sp hCall hCc hSig
  rcases hCall with ⟨buf, rfl, rfl, rfl⟩
  have hCcEq : cc = aapcs64CallConv 7 1 0 0 false := by
    have : cryptoMlKemEncaps1Top_ccTable.lookup 1 = some (aapcs64CallConv 7 1 0 0 false) := by
      decide
    rw [encaps1Ext] at hCc
    exact Option.some.inj (hCc.symm.trans this)
  subst hCcEq
  have hSigEq : sig = CallSig.c 7 1 18192 .sysv := by
    have : callConvToCallSig? (aapcs64CallConv 7 1 0 0 false) 18192 .sysv =
        some (CallSig.c 7 1 18192 .sysv) := rfl
    exact Option.some.inj (hSig.symm.trans this)
  subst hSigEq
  dsimp only [encaps1Ext, symSer]
  have hOk := encapsulate1_serialized_ok onExit hpl sretPtr buf randPtr esPtr 2080#64
    ssPtr 32#64 .full dqRand hdr64 randBytes
  refine fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 7) (nRets := 1) (stackNeed := 18192)
    (Nat.le_refl _) ?_ ?_ hOk
  · intro rb
    dsimp only [serPre, aapcs64GprVals, encapsulate1SerializedSpec]
    refine pure_sepConj_elim_left fun ⟨hxs, hsret, hhdr, hrand, hmat⟩ => ?_
    injection hxs with hx0 hxs; injection hxs with hx1 hxs
    injection hxs with hx2 hxs; injection hxs with hx3 hxs
    injection hxs with hx4 hxs; injection hxs with hx5 hxs
    injection hxs with hx6 _
    refine pure_sepConj_intro_left
      ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, by decide, by decide, hsret, hhdr, hrand, hmat⟩ ?_
    sep_perm
  · intro rb rb'
    dsimp only [serPost, encapsulate1SerializedSpec]
    sep_perm

private theorem ctx_encaps1_veneers {pl : LinkPlacement} (hpl : Encaps1Placement pl) :
    Encaps1LoadedCtx pl ⊢ AtomVeneersLoaded encapsulate1Atom pl := by
  refine Entails.trans (by sep_frame : Encaps1LoadedCtx pl ⊢ emp) ?_
  refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have hoff : r.offset = 0x60 := by
    have hall : encapsulate1Atom.relocs.all (fun x => decide (x.offset = 0x60)) = true := by
      decide
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  rw [hoff]
  exact hpl.ven_wrap_ser

private theorem encaps1Prog_linked (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : Encaps1Placement pl)
    (sretPtr randPtr esPtr ssPtr : BitVec 64) (dqRand : Dfrac)
    (hdr64 randBytes : List (BitVec 8)) :
    Arm64ProgLinked onExit (Encaps1LoadedCtx pl) encaps1Prog
      (encaps1Ext pl sretPtr randPtr esPtr ssPtr dqRand hdr64 randBytes)
      encaps1StackOf .sysv := by
  refine arm64ProgLinked_add
    (arm64ProgLinked_empty
      (encaps1Ext_sound onExit hpl sretPtr randPtr esPtr ssPtr dqRand hdr64 randBytes))
    (cc := cryptoMlKemEncaps1Top_cc) rfl ?_
  intro envCtx hSym _hInd hConvs hCalls
  have hlower := cryptoMlKemEncaps1Top_lowerSoundWith onExit pl (Encaps1LoadedCtx pl) envCtx
    18192 (fun _ => 18192) (ctx_encaps1 pl) (ctx_encaps1_veneers hpl)
    (fun _ _ => Nat.le_refl _) ?_
  · exact hlower
  · intro desc calleeCc sig spec hMem hCc hSig hCall
    have hDesc : desc = {
        sym := 0, target := .atom encapsulate1SerializedAtom.id 0, addend := 0,
        ccId := 1, stackNeed := 0, flavor := .sysv, preserveDRegs := [] } :=
      List.mem_singleton.mp hMem
    subst hDesc
    refine ⟨rfl, ?_⟩
    have hRes : pl.resolveTarget (.atom encapsulate1SerializedAtom.id 0) 0 =
        (encaps1Ext pl sretPtr randPtr esPtr ssPtr dqRand hdr64 randBytes).symAddr 0 := by
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, encaps1Ext]
    rw [hRes]
    exact hCalls 0 1 calleeCc sig spec hCc hSig hCall

/-! ## 3. Standalone `mlkemEncaps1Spec` & `mlkemEncaps1CallSpec` Proofs -/

/-- Standalone `18,336`-byte AAPCS64 specification for `mlkem768::incremental::encapsulate1`
(`144` B wrapper frame + `18,192` B `encapsulate1_serialized` frame). -/
noncomputable abbrev mlkemEncaps1Spec
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) : AbiSpec :=
  mlkemEncaps1CallSpec mlkem768Incremental
    hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand 18336

private theorem wpOps_prog_store_elim_bupd
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {a v : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} :
    |==> ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg ab onExit (.store w a v :: rest) env k ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg ab onExit (.store w a v :: rest) env k := by
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp, ProofLib.Core.V5.progArch, arm64V4Arch]
  change |==> (emp ∗ |==> _) ⊢ emp ∗ |==> _
  rw [AtomSep.emp_sepConj, bupd_trans]
  exact Entails.rfl

private theorem encaps1_wp_body (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32)
    (hterm : Mlkem768Encaps1Terminates hdr)
    (hhdr_lt64w : hdr.length < 2 ^ 64) (hsret_bnd : sretPtr.toNat + 961 ≤ 2 ^ 64) :
    (ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
      ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList) ⊢
      wpProgCall arm64V4Arch .erased encaps1Prog
        (encaps1Ext pl sretPtr randPtr esPtr ssPtr dqRand (hdr.take 64) rand.toList)
        { tlsBase := 0#64 } (fun o _ => onExit o) symEncaps1 0
        ([sretPtr, hdrPtr, BitVec.ofNat 64 hdr.length, randPtr, esPtr, 2080#64, ssPtr, 32#64].map
          (Val.int .w64))
        (fun rets =>
          ⌜rets = []⌝ ∗
          MlkemEncaps1OutOwn sretPtr esPtr ssPtr (mlkem768Incremental.encaps1 hdr rand) ∗
          ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList) := by
  prog_inline
  intro ab _
  dsimp only [List.map]
  prog_steps_block
  by_cases hge : 64 ≤ hdr.length
  · -- Valid `≥ 64`-byte header path (`blk[2]`)
    have hgt : (63#64).ult (BitVec.ofNat 64 hdr.length) = true := by
      simp only [BitVec.ult, decide_eq_true_iff, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hhdr_lt64w]; omega
    simp only [hgt, ite_true]
    have hmat_full : Shake128MatrixTerminates (hdr.take 32) 3 := by
      rcases hterm with hlt | hmat
      · omega
      · exact hmat
    set hdr64 := hdr.take 64 with hhdr64_def
    have hhdr64_len : hdr64.length = 64 := List.length_take_of_le hge
    have hmat64 : Shake128MatrixTerminates (hdr64.take 32) 3 := by
      have ht32 : hdr64.take 32 = hdr.take 32 := by
        rw [hhdr64_def, List.take_take, Nat.min_eq_left (by decide)]
      rw [ht32]; exact hmat_full
    have hhdr_split : ptsTo hdrPtr dqHdr hdr =
        (ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo (hdrPtr + 64#64) dqHdr (hdr.drop 64)) := by
      conv_lhs => rw [← List.take_append_drop 64 hdr]
      rw [ptsTo_append (by rw [← List.length_append, List.take_append_drop]; omega), hhdr64_len]
    rw [hhdr_split]
    prog_alloca_split (ab 0) into [1, 16, 16, 15, 16, 15, 16, 16, 16, 1]
    prog_steps_block
    dsimp only [ProofLib.V4.MemW.bytes]
    repeat rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp [hhdr64_len])]
    -- Split the 4 stored 16-byte slices at byte 1 (`1 + 15`) and re-pack overlapping slots
    have hsplit15 : ∀ (p p1 : BitVec 64) (off off1 : Nat),
        off + 16 ≤ 64 → p + 1#64 = p1 → off + 1 = off1 →
        ptsTo p .full ((hdr64.drop off).take 16) =
          (ptsTo p .full ((hdr64.drop off).take 1) ∗
           ptsTo p1 .full ((hdr64.drop off1).take 15)) := by
      intro p p1 off off1 hoff hp ho
      subst hp ho
      rw [show (16 : Nat) = 1 + 15 from rfl, slice_take_drop_split hdr64 off 15,
          ptsTo_append (by simp [hhdr64_len]; omega)]
      have hlen1 : ((hdr64.drop off).take 1).length = 1 := by simp [hhdr64_len]; omega
      rw [hlen1]
    have hmerge15 : ∀ (p : BitVec 64) (off : Nat), off + 16 ≤ 64 →
        (ptsTo p .full ((hdr64.drop off).take 15) ∗
         ptsTo (p + 15#64) .full ((hdr64.drop (off + 15)).take 1)) =
        ptsTo p .full ((hdr64.drop off).take 16) := by
      intro p off hoff
      rw [← slice_merge_15_1 hdr64 off, ptsTo_append (by simp [hhdr64_len]; omega)]
      have hlen15 : ((hdr64.drop off).take 15).length = 15 := by simp [hhdr64_len]; omega
      rw [hlen15]
    rw [hsplit15 (ab 0 + 79#64) (ab 0 + 80#64) 16 17 (by decide) (by rw [BitVec.add_assoc]; rfl) rfl,
        hsplit15 (ab 0 + 95#64) (ab 0 + 96#64) 32 33 (by decide) (by rw [BitVec.add_assoc]; rfl) rfl,
        hsplit15 (ab 0 + 111#64) (ab 0 + 112#64) 48 49 (by decide) (by rw [BitVec.add_assoc]; rfl) rfl,
        hsplit15 (ab 0 + 48#64) (ab 0 + 49#64) 48 49 (by decide) (by rw [BitVec.add_assoc]; rfl) rfl]
    have hm80 : (ptsTo (ab 0 + 80#64) .full ((hdr64.drop 17).take 15) ∗
        ptsTo (ab 0 + 95#64) .full ((hdr64.drop 32).take 1)) =
        ptsTo (ab 0 + 80#64) .full ((hdr64.drop 17).take 16) := by
      simpa [BitVec.add_assoc] using hmerge15 (ab 0 + 80#64) 17 (by decide)
    have hm96 : (ptsTo (ab 0 + 96#64) .full ((hdr64.drop 33).take 15) ∗
        ptsTo (ab 0 + 111#64) .full ((hdr64.drop 48).take 1)) =
        ptsTo (ab 0 + 96#64) .full ((hdr64.drop 33).take 16) := by
      simpa [BitVec.add_assoc] using hmerge15 (ab 0 + 96#64) 33 (by decide)
    have hun15 : ∀ (p p1 : BitVec 64), p + 15#64 = p1 →
        (ptsToUninit p 15 ∗ ptsToUninit p1 1) = ptsToUninit p 16 := by
      intro p p1 hp; subst hp
      rw [show (16 : Nat) = 15 + 1 from rfl, ptsToUninit_add (by decide)]
    have hdrop1 : ∀ (p : BitVec 64) (off : Nat), off < 64 →
        ptsTo p .full ((hdr64.drop off).take 1) ⊢ |==> ptsToUninit p 1 := by
      intro p off hoff
      have hlen1 : ((hdr64.drop off).take 1).length = 1 := by simp [hhdr64_len]; omega
      simpa [hlen1] using ptsTo_uninit_of_full p ((hdr64.drop off).take 1)
    let P_pack :=
      (ptsTo (ab 0 + 48#64) .full ((hdr64.drop 48).take 1) ∗
        ptsTo (ab 0 + 49#64) .full ((hdr64.drop 49).take 15)) ∗
      (ptsTo (ab 0 + 111#64) .full ((hdr64.drop 48).take 1) ∗
        ptsTo (ab 0 + 112#64) .full ((hdr64.drop 49).take 15)) ∗
      (ptsTo (ab 0 + 95#64) .full ((hdr64.drop 32).take 1) ∗
        ptsTo (ab 0 + 96#64) .full ((hdr64.drop 33).take 15)) ∗
      (ptsTo (ab 0 + 79#64) .full ((hdr64.drop 16).take 1) ∗
        ptsTo (ab 0 + 80#64) .full ((hdr64.drop 17).take 15)) ∗
      ptsToUninit (ab 0 + 33#64) 15 ∗ ptsToUninit (ab 0 + 64#64) 15
    have hpack : P_pack ⊢
        |==> (ptsToUninit (ab 0 + 33#64) 16 ∗
          ptsTo (ab 0 + 49#64) .full ((hdr64.drop 49).take 15) ∗
          ptsToUninit (ab 0 + 64#64) 16 ∗
          ptsTo (ab 0 + 80#64) .full ((hdr64.drop 17).take 16) ∗
          ptsTo (ab 0 + 96#64) .full ((hdr64.drop 33).take 16) ∗
          ptsTo (ab 0 + 112#64) .full ((hdr64.drop 49).take 15)) := by
      dsimp only [P_pack]
      have hboth := bupd_sep_pair (hdrop1 (ab 0 + 79#64) 16 (by decide))
        (hdrop1 (ab 0 + 48#64) 48 (by decide))
      refine Entails.trans (Q := (ptsTo (ab 0 + 79#64) .full ((hdr64.drop 16).take 1) ∗
          ptsTo (ab 0 + 48#64) .full ((hdr64.drop 48).take 1)) ∗
        (ptsTo (ab 0 + 49#64) .full ((hdr64.drop 49).take 15) ∗
          ptsTo (ab 0 + 111#64) .full ((hdr64.drop 48).take 1) ∗
          ptsTo (ab 0 + 112#64) .full ((hdr64.drop 49).take 15) ∗
          ptsTo (ab 0 + 95#64) .full ((hdr64.drop 32).take 1) ∗
          ptsTo (ab 0 + 96#64) .full ((hdr64.drop 33).take 15) ∗
          ptsTo (ab 0 + 80#64) .full ((hdr64.drop 17).take 15) ∗
          ptsToUninit (ab 0 + 33#64) 15 ∗ ptsToUninit (ab 0 + 64#64) 15)) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ hboth) ?_
      refine Entails.trans (bupd_frame_r _ _) ?_
      refine bupd_mono ?_
      rw [← hun15 (ab 0 + 33#64) (ab 0 + 48#64) (by rw [BitVec.add_assoc]; rfl),
          ← hun15 (ab 0 + 64#64) (ab 0 + 79#64) (by rw [BitVec.add_assoc]; rfl),
          ← hm80, ← hm96]
      sep_perm
    let F_mid :=
      (ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
        (ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo (hdrPtr + 64#64) dqHdr (hdr.drop 64)) ∗
        ptsTo randPtr dqRand rand.toList) ∗
      ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 1#64) 16 ∗
      ptsToUninit (ab 0 + 17#64) 16 ∗ ptsToUninit (ab 0 + 127#64) 1
    refine Entails.trans (Q := P_pack ∗ F_mid) (by dsimp only [P_pack, F_mid]; sep_perm) ?_
    refine Entails.trans (sepConj_mono_left F_mid hpack) ?_
    refine Entails.trans (bupd_frame_r _ F_mid) ?_
    refine Entails.trans (bupd_mono ?_) wpOps_prog_store_elim_bupd
    dsimp only [F_mid]
    have hl1 : ((hdr64.drop 1).take 16).length = 16 := by simp [hhdr64_len]
    have hl17 : ((hdr64.drop 17).take 16).length = 16 := by simp [hhdr64_len]
    have hl33 : ((hdr64.drop 33).take 16).length = 16 := by simp [hhdr64_len]
    have hl49 : ((hdr64.drop 49).take 15).length = 15 := by simp [hhdr64_len]
    prog_steps_block
    simp only [List.drop_zero, List.take_take, Nat.min_self,
      ProofLib.V4.Val.encodeLE_decodeLE .w128 hl1,
      ProofLib.V4.Val.encodeLE_decodeLE .w128 hl17,
      ProofLib.V4.Val.encodeLE_decodeLE .w128 hl33]
    -- Reassemble `[ab 0 .. ab 0 + 64)` into `ptsTo (ab 0) .full hdr64`
    have hab64 :
        (ptsTo (ab 0) .full [hdr64[0]'(by omega)] ∗
         ptsTo (ab 0 + 1#64) .full ((hdr64.drop 1).take 16) ∗
         ptsTo (ab 0 + 17#64) .full ((hdr64.drop 17).take 16) ∗
         ptsTo (ab 0 + 33#64) .full ((hdr64.drop 33).take 16) ∗
         ptsTo (ab 0 + 49#64) .full ((hdr64.drop 49).take 15)) =
        ptsTo (ab 0) .full hdr64 := by
      conv_rhs => rw [← hdr64_reassemble hdr64 hhdr64_len]
      have hlen1 : ([hdr64[0]'(by omega)] : List (BitVec 8)).length = 1 := rfl
      rw [ptsTo_append (by simp only [List.length_append, hlen1, hl1, hl17, hl33, hl49]; decide)]
      rw [ptsTo_append (by simp only [List.length_append, hlen1, hl1, hl17, hl33]; decide)]
      rw [ptsTo_append (by simp only [List.length_append, hlen1, hl1, hl17]; decide)]
      rw [ptsTo_append (by simp only [hlen1, hl1]; decide)]
      simp only [List.length_append, hlen1, hl1, hl17, hl33, sepConj_assoc]
    -- Call external `encapsulate1_serialized`
    refine wpProgOps_call_ext_gpr1 (sym := symSer) (cc := 1) (nArgs := 7)
      (xs := [sretPtr, ab 0, randPtr, esPtr, 2080#64, ssPtr, 32#64])
      (F := ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo (hdrPtr + 64#64) dqHdr (hdr.drop 64) ∗
        ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗
        ptsTo (ab 0 + 64#64) .full ((hdr64.drop 1).take 16) ∗
        ptsTo (ab 0 + 80#64) .full ((hdr64.drop 17).take 16) ∗
        ptsTo (ab 0 + 96#64) .full ((hdr64.drop 33).take 16) ∗
        ptsTo (ab 0 + 112#64) .full ((hdr64.drop 49).take 15) ∗
        ptsToUninit (ab 0 + 127#64) 1)
      rfl ⟨ab 0, rfl, rfl, rfl⟩
      (by simp [ProofLib.V4.envGetList]) rfl ?_ ?_
    · dsimp only [serPre]
      refine Entails.trans ?_
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hsret_bnd, hhdr64_len, rand.2, hmat64⟩ Entails.rfl))
      rw [← hab64]
      sep_perm
    · intro _r0
      dsimp only [serPost]
      prog_steps_block
      prog_reclaim
      rw [← outOwn_of_ge64 sretPtr esPtr ssPtr hdr rand hge]
      dsimp only [hdr64]
      sep_perm
  · -- Short `< 64`-byte header error path (`blk[1]`)
    have hlt : hdr.length < 64 := Nat.lt_of_not_ge hge
    have hgt : (63#64).ult (BitVec.ofNat 64 hdr.length) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hhdr_lt64w]; omega
    simp only [hgt, Bool.false_eq_true, ite_false]
    have hsret2 : ptsToUninit sretPtr 961 =
        (ptsToUninit sretPtr 2 ∗ ptsToUninit (sretPtr + 2#64) 959) := by
      rw [show (961 : Nat) = 2 + 959 from rfl, ptsToUninit_add (by decide)]
    rw [hsret2]
    prog_steps_block
    have h16 : ProofLib.V4.Val.encodeLE .w16 (.int .w16 1#16) = [1#8] ++ [0#8] := rfl
    rw [h16, ptsTo_append (by decide)]
    simp only [List.length_singleton]
    have hm960 : (ptsToUninit (sretPtr + 1#64) 1 ∗ ptsToUninit (sretPtr + 2#64) 959) =
        ptsToUninit (sretPtr + 1#64) 960 := by
      rw [show (960 : Nat) = 1 + 959 from rfl, ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc]; rfl
    have hdrop0 : ptsTo (sretPtr + 1#64) .full [0#8] ⊢ |==> ptsToUninit (sretPtr + 1#64) 1 :=
      ptsTo_uninit_of_full (sretPtr + 1#64) [0#8]
    rw [outOwn_of_lt64 sretPtr esPtr ssPtr hdr rand hlt]
    dsimp only [ptsToU8]
    let F_err :=
      ptsTo sretPtr .full [1#8] ∗ ptsToUninit (sretPtr + 2#64) 959 ∗
      ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
      ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList ∗
      ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
        cryptoMlKemEncaps1Top_l2.allocas ab
    refine Entails.trans (Q := ptsTo (sretPtr + 1#64) .full [0#8] ∗ F_err)
      (by dsimp only [F_err]; sep_perm) ?_
    refine Entails.trans (sepConj_mono_left F_err hdrop0) ?_
    refine Entails.trans (bupd_frame_r _ F_err) ?_
    refine bupd_mono ?_
    dsimp only [F_err]
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left trivial Entails.rfl))
    rw [← hm960]
    sep_perm

/-- End-to-end `AbiCallOk` for `mlkemEncaps1Sym` at exact `18,336`-byte stack budget. -/
theorem mlkem_encaps1_ok (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : Encaps1Placement pl)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) :
    AbiCallOk onExit (pl.symAddr mlkemEncaps1Sym) (Encaps1LoadedCtx pl)
      (mlkemEncaps1Spec hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand) := by
  rw [hpl.sym_encaps1]
  have hLinked := encaps1Prog_linked onExit hpl sretPtr randPtr esPtr ssPtr dqRand
    (hdr.take 64) rand.toList
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      ⌜args = ([sretPtr, hdrPtr, BitVec.ofNat 64 hdr.length, randPtr, esPtr,
          2080#64, ssPtr, 32#64].map (Val.int .w64)) ∧
        Mlkem768Encaps1Terminates hdr ∧
        hdr.length < 2 ^ 64 ∧ sretPtr.toNat + 961 ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
      ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList
    post := fun _ rets =>
      ⌜rets = []⌝ ∗
      MlkemEncaps1OutOwn sretPtr esPtr ssPtr (mlkem768Incremental.encaps1 hdr rand) ∗
      ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList
  }
  have hOkV4 : AbiCallOk onExit (pl.atomAddr encapsulate1Atom.id) (Encaps1LoadedCtx pl)
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cryptoMlKemEncaps1Top_cc 18336 v4Spec) .sysv := by
    have h := abiCallOk_of_wpProgCall (sym := symEncaps1) (ccId := 0)
      (cc := cryptoMlKemEncaps1Top_cc) (spec := v4Spec)
      hLinked rfl rfl fun args => by
        dsimp only [v4Spec]
        refine pure_sepConj_elim_left fun ⟨hargs, hterm, hhdr_lt64w, hsret_bnd⟩ => ?_
        subst hargs
        exact encaps1_wp_body onExit hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand
          hdr rand hterm hhdr_lt64w hsret_bnd
    simpa [encaps1Ext, symEncaps1, encaps1StackOf] using h
  refine AbiCallOk.conseq
    (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cryptoMlKemEncaps1Top_cc 18336 v4Spec)
    (Nat.le_refl _) ?_ ?_ hOkV4
  · intro rb
    dsimp only [mlkemEncaps1Spec, mlkemEncaps1CallSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec,
      v4Spec, readCallConvArgs, cryptoMlKemEncaps1Top_cc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8,
        hterm, hhdr_lt64w, _, _, _, _, hsret_bnd⟩ => ?_
    refine pure_sepConj_intro_left ⟨?_, hterm, hhdr_lt64w, hsret_bnd⟩ ?_
    · simp [ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
        ProofLib.Arm64.V4.Arm64Loc.x0, ProofLib.Arm64.V4.Arm64Loc.x1,
        ProofLib.Arm64.V4.Arm64Loc.x2, ProofLib.Arm64.V4.Arm64Loc.x3,
        ProofLib.Arm64.V4.Arm64Loc.x4, ProofLib.Arm64.V4.Arm64Loc.x5,
        ProofLib.Arm64.V4.Arm64Loc.x6, ProofLib.Arm64.V4.Arm64Loc.x8,
        AtomSep.MachineRegs.readGpr,
        hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8]
    · sep_perm
  · intro rb rb'
    dsimp only [mlkemEncaps1Spec, mlkemEncaps1CallSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec,
      v4Spec]
    refine pure_sepConj_elim_left fun _ => ?_
    sep_perm

/-- Generalized `AbiCallOk` matching `Cli.SpqrSendExtDeps.mlkemEncaps1CallSpec mlkem768Incremental`
for any caller `stackNeed ≥ 18336`. -/
theorem mlkem_encaps1_call_ok (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : Encaps1Placement pl)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32)
    (stackNeed : Nat) (hstack : 18336 ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr mlkemEncaps1Sym) (Encaps1LoadedCtx pl)
      (mlkemEncaps1CallSpec mlkem768Incremental
        hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed) :=
  AbiCallOk.conseq
    (spec := mlkemEncaps1Spec hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand)
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (mlkem_encaps1_ok onExit hpl hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand)

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Top
