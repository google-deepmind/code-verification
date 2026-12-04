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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` `Err(MacVerifyFailed)` Path (`ChunkedRecvNoHdrErr`)

Proves the `Err(.macVerifyFailed)` exit (`0x434..0x4dc`) of `noHdrRecvHdrChunkAtom` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrErr

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_remerge_eq ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_intro_left bupd_frame_l
)
open Carbon.Pure (readSlice writeSlice writeSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyDecoder Authenticator MlKem
)
open LibsignalBinary.Proofs.Spqr.Defs (
  PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement resultErrNicheWord noHdrRecvHdrChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (NoHdrRecvHdrResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure (
  ekDec ekDecBucketBytes ekDecBytes ekDecBuckets_length getElem_writeSlice
  ptsTo_ekDecBuckets_entails_sortedSetSliceOwn ptsTo_macErr_entails_spqrErrorOwn SimdEq
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp (reaches_perm_tail)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec (
  vecHdrBytes SpqrByteVecBufOwn NoHdrExitStackOwn
  spqrByteVecBufOwn_dealloc_bupd reaches_bupd_tail reaches_unpack_call_exists
  readSlice_auth48_0 readSlice_auth48_8 readSlice_auth48_24
  no_hdr_cleanup_4ac_reaches stack5_bupd_exit
)

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

private theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

private theorem leBytes128_len (w : BitVec 128) : (leBytes128 w).length = 16 := rfl

attribute [local simp]
  Carbon.Pure.leBytes16_length Carbon.Pure.leBytes32_length
  Carbon.Pure.leBytes64_length Carbon.Pure.leBytes128_length

private theorem ws_len {bs patch : List (BitVec 8)} {off n : Nat}
    (hbs : bs.length = n) (hle : off + patch.length ≤ n) :
    (writeSlice bs off patch).length = n := by
  rw [writeSlice_length (by omega)]; exact hbs

private theorem macErr_write32_props {out32 : List (BitVec 8)} (h32 : out32.length = 32)
    (q0 : BitVec 128) (w8 : BitVec 64) :
    let final32 :=
      writeSlice
        (writeSlice
          (writeSlice
            (writeSlice out32 8 [3#8])
            0 (leBytes64 0xfffffffffffffffe#64))
          9 (leBytes128 q0))
        24 (leBytes64 w8)
    final32.length = 32 ∧
      final32.take 8 = leBytes64 resultErrNicheWord ∧
      (final32.drop 8).length = 24 ∧
      (final32.drop 8)[0]? = some 3#8 := by
  intro final32
  have hl16 : (leBytes128 q0).length = 16 := rfl
  have hl8a : (leBytes64 0xfffffffffffffffe#64).length = 8 := rfl
  have hl8b : (leBytes64 w8).length = 8 := rfl
  have hl1 : ([3#8] : List (BitVec 8)).length = 1 := rfl
  generalize hd1 : writeSlice out32 8 [3#8] = d1
  have hd1_len : d1.length = 32 := by subst hd1; rw [writeSlice_length (by omega)]; exact h32
  generalize hd2 : writeSlice d1 0 (leBytes64 0xfffffffffffffffe#64) = d2
  have hd2_len : d2.length = 32 := by subst hd2; rw [writeSlice_length (by omega)]; exact hd1_len
  generalize hd3 : writeSlice d2 9 (leBytes128 q0) = d3
  have hd3_len : d3.length = 32 := by subst hd3; rw [writeSlice_length (by omega)]; exact hd2_len
  have hfin_len : final32.length = 32 := by
    dsimp only [final32]; rw [hd1, hd2, hd3, writeSlice_length (by omega)]; exact hd3_len
  have htake : final32.take 8 = leBytes64 resultErrNicheWord := by
    refine List.ext_getElem (by rw [List.length_take_of_le (by omega)]; rfl) fun i hi _ => ?_
    have hi8 : i < 8 := by rw [List.length_take_of_le (by omega)] at hi; exact hi
    rw [List.getElem_take]
    dsimp only [final32]
    simp only [hd1, hd2, hd3]
    rw [getElem_writeSlice (by omega) (by omega)]
    have hlt24 : i < 24 := by omega
    simp only [hlt24, ↓reduceDIte]
    subst hd3
    rw [getElem_writeSlice (by omega) (by omega)]
    have hlt9 : i < 9 := by omega
    simp only [hlt9, ↓reduceDIte]
    subst hd2
    rw [getElem_writeSlice (by omega) (by omega)]
    have hn0 : ¬(i < 0) := by omega
    have hlt08 : i < 0 + (leBytes64 0xfffffffffffffffe#64).length := by omega
    simp only [hn0, hlt08, ↓reduceDIte]
    rfl
  have hdrop0 : (final32.drop 8)[0]? = some 3#8 := by
    rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega)]
    congr 1
    dsimp only [final32]
    simp only [hd1, hd2, hd3]
    rw [getElem_writeSlice (by omega) (by omega)]
    simp only [show (8 : Nat) < 24 by omega, ↓reduceDIte]
    subst hd3
    rw [getElem_writeSlice (by omega) (by omega)]
    simp only [show (8 : Nat) < 9 by omega, ↓reduceDIte]
    subst hd2
    rw [getElem_writeSlice (by omega) (by omega)]
    have hn0 : ¬((8 : Nat) < 0) := by omega
    have hn8 : ¬((8 : Nat) < 0 + (leBytes64 0xfffffffffffffffe#64).length) := by omega
    simp only [hn0, hn8, ↓reduceDIte]
    subst hd1
    rw [getElem_writeSlice (by omega) (by omega)]
    have hn8' : ¬((8 : Nat) < 8) := by omega
    have hlt9 : (8 : Nat) < 8 + ([3#8] : List (BitVec 8)).length := by omega
    simp only [hn8', hlt9, ↓reduceDIte]
    rfl
  exact ⟨hfin_len, htake, by rw [List.length_drop, hfin_len], hdrop0⟩

private theorem readSlice_leBytes64_0 (w : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 w) 0 8) 0 = w := by
  unfold readSlice
  rw [List.drop_zero, List.take_of_length_le (by rw [leBytes64_len]),
      Carbon.word64OfBytesLE_leBytes64]

/-- `Err(.macVerifyFailed)` exit path (`0x434..0x4dc`): frees `hdr`, `rootKey`, `macKey`, writes
`resultErrNicheWord` + `SpqrErrorOwn .macVerifyFailed` to `outPtr`, drops `ekDec` (`sp + 0x200`),
and runs shared `0x4ac..0x4dc` cleanup. -/
theorem no_hdr_err_434_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr : BitVec 64)
    (rootCap macKeyCap hdrFullCap : Nat)
    (auth : Authenticator) (hdr mac hdrFull outInit480 scratch80 pad7Ek : List (BitVec 8))
    (dec' : PolyDecoder) (pa sa stackCap : Nat)
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64) (hout_len : outInit480.length = 0x1e0)
    (hsp_al : sp0.toNat % 16 = 0) (hsp_bnd : sp0.toNat + 0x610 ≤ 2 ^ 64)
    (hscr_len : scratch80.length = 0x50) (hpad7_ek : pad7Ek.length = 7)
    (hhdr64 : hdr.length = 64) (hhdr_nz : hdrPtr ≠ 0#64)
    (hmac_le : mac.length ≤ 32) (hmac_nz : macPtr ≠ 0#64)
    (hr_le : auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63)
    (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63)
    (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hhf_le : hdrFull.length ≤ hdrFullCap) (hhf_cap : hdrFullCap < 2 ^ 63)
    (hhf_nz : hdrFullPtr ≠ 0#64) (hhf_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hsn_dealloc : deps.deallocSN ≤ stackCap)
    (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (R : SepProp)
    (hsp : rb.sp = sp0) (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap)
    (hx22 : rb.x22 = BitVec.ofNat 64 mac.length)
    (hx23 : rb.x23 = macPtr) (hx25 : rb.x25 = hdrPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' : Nat),
      rb'.sp = sp0 →
      SimdEq rb rb' →
      pa ≤ pa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗
          NoHdrRecvHdrResOwn (F := F) m.Block outPtr .full (.error (.err .macVerifyFailed)) ∗
          NoHdrExitStackOwn sp0 ∗ m.Heap pa' sa ∗ R)
        post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x434#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        ptsTo outPtr .full outInit480 ∗
        ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
        ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
        ptsTo (sp0 + 0x20#64) .full
          (vecHdrBytes rootCap rootPtr auth.rootKey.length ++
            vecHdrBytes macKeyCap macKeyPtr auth.macKey.length) ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗
        ptsTo (sp0 + 0x390#64) .full scratch80 ∗
        ptsTo hdrPtr .full hdr ∗ m.Block hdrPtr 64 ∗
        (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr auth.macKey ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        m.Heap pa sa ∗ R)
      post := by
  have hven440 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x440 = none := hpl.ven_no_hdr 0x440 (by decide)
  have hven45c : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x45c = none := hpl.ven_no_hdr 0x45c (by decide)
  have hven470 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x470 = none := hpl.ven_no_hdr 0x470 (by decide)
  have hven4a8 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x4a8 = none := hpl.ven_no_hdr 0x4a8 (by decide)
  let auth48 :=
    vecHdrBytes rootCap rootPtr auth.rootKey.length ++
      vecHdrBytes macKeyCap macKeyPtr auth.macKey.length
  have hauth48_len : auth48.length = 48 := rfl
  have hdec_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x58) (n2 := 0x190) (by omega)
  have hek_bnd : (sp0 + 0x200#64).toNat + 0x190 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x200) (n2 := 0x190) (by omega)
  let baseMid : SepProp :=
    ptsTo outPtr .full outInit480 ∗
      ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
      ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
      ptsTo (sp0 + 0x20#64) .full auth48 ∗
      PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
      ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗
      ptsTo (sp0 + 0x390#64) .full scratch80 ∗
      (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
      SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull
  -- Continuation at `0x474` (after `hdr`, `rootKey`, and `macKey` are freed):
  have hat474 :
      ∀ rb3 : MachineRegs,
        rb3.sp = sp0 → SimdEq rb rb3 → rb3.x19 = outPtr → rb3.x20 = BitVec.ofNat 64 hdrFullCap →
        rb3.x21 = hdrFullPtr → rb3.x22 = BitVec.ofNat 64 mac.length →
        rb3.x23 = macPtr → rb3.x26 = sp0 + 0x390#64 →
        Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x474#64)
          (ctx ∗ regsOwn rb3 ∗ StackBelow sp0 stackCap ∗ baseMid ∗ m.Heap pa sa ∗ R)
          post := by
    intro rb3 hsp3 hsimd3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx26_3
    dsimp only [baseMid]
    set out32 := outInit480.take 32
    have hout32_len : out32.length = 32 := List.length_take_of_le (by omega)
    have hout_split : ptsTo outPtr .full outInit480 =
        (ptsTo outPtr .full out32 ∗
          ptsTo (outPtr + 0x20#64) .full (outInit480.drop 32)) := by
      dsimp only [out32]
      conv_lhs => rw [← List.take_append_drop 32 outInit480]
      rw [ptsTo_append (by rw [hout32_len, List.length_drop, hout_len]; omega), hout32_len]
    have hek_split : ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) =
        (ptsTo (sp0 + 0x200#64) .full (List.replicate 16 ekDecBucketBytes).flatten ∗
          ptsTo ((sp0 + 0x200#64) + 0x180#64) .full (leBytes64 576#64 ++ [0#8] ++ pad7Ek)) := by
      unfold ekDecBytes
      have hlen16 : (leBytes64 576#64 ++ ([0#8] ++ pad7Ek)).length = 16 := by
        rw [List.length_append, List.length_append, leBytes64_len, List.length_singleton, hpad7_ek]
      rw [List.append_assoc, List.append_assoc,
          ptsTo_append (by rw [ekDecBuckets_length, hlen16]; decide), ekDecBuckets_length]
      simp only [List.append_assoc]
    rw [hout_split, hek_split]
    have hrb3_eq : rb3 = { rb3 with sp := sp0, x19 := outPtr, x26 := sp0 + 0x390#64 } := by
      cases rb3; dsimp only at hsp3 hx19_3 hx26_3; subst hsp3 hx19_3 hx26_3; rfl
    rw [hrb3_eq]
    sym_steps to 0x490
    set o1 := writeSlice out32 _ _; have ho1 : o1.length = 32 := ws_len hout32_len (by simp)
    set s1 := writeSlice scratch80 _ _; have hs1 : s1.length = 80 := ws_len hscr_len (by simp)
    sym_steps to 0x494
    set scratch80' := writeSlice s1 _ _
    have hscr'_len : scratch80'.length = 0x50 := ws_len hs1 (by simp)
    sym_steps to 0x4a0
    set o2 := writeSlice o1 _ _; have ho2 : o2.length = 32 := ws_len ho1 (by simp)
    sym_steps to 0x4a4
    set o3 := writeSlice o2 _ _; have ho3 : o3.length = 32 := ws_len ho2 (by simp)
    sym_steps to 0x4a8
    dsimp only [o1, o2, o3, s1, scratch80'] at hscr'_len ⊢
    let scratch80_fin :=
      writeSlice
        (writeSlice scratch80 0 (leBytes128 (word128OfBytesLE (readSlice scratch80 32 16) 0)))
        15 (leBytes64 (word64OfBytesLE (readSlice scratch80 47 8) 0))
    obtain ⟨_, hfin_take, hfin_drop_len, hfin_drop0⟩ :=
      macErr_write32_props hout32_len
        (word128OfBytesLE (readSlice scratch80_fin 0 16) 0)
        (word64OfBytesLE (readSlice scratch80 47 8) 0)
    let final32 :=
      writeSlice
        (writeSlice
          (writeSlice
            (writeSlice out32 8 [3#8])
            0 (leBytes64 0xfffffffffffffffe#64))
          9 (leBytes128 (word128OfBytesLE (readSlice scratch80_fin 0 16) 0)))
        24 (leBytes64 (word64OfBytesLE (readSlice scratch80 47 8) 0))
    have hout_err :
        (ptsTo outPtr .full final32 ∗ ptsTo (outPtr + 0x20#64) .full (outInit480.drop 32)) ⊢
          NoHdrRecvHdrResOwn (F := F) m.Block outPtr .full (.error (.err .macVerifyFailed)) := by
      unfold NoHdrRecvHdrResOwn
      apply Entails.trans _ (sepExists_intro _ (outInit480.drop 32))
      refine Entails.trans ?_ (pure_intro_left ⟨hout_bnd, by rw [List.length_drop, hout_len]⟩)
      have hsplit32 : ptsTo outPtr .full final32 =
          (ptsTo outPtr .full (final32.take 8) ∗ ptsTo (outPtr + 8#64) .full (final32.drop 8)) := by
        conv_lhs => rw [← List.take_append_drop 8 final32]
        have ht8 : (final32.take 8).length = 8 := by rw [hfin_take]; rfl
        rw [ptsTo_append (by rw [ht8, hfin_drop_len]; decide), ht8]
      rw [hsplit32, hfin_take]
      change (ptsToU64 outPtr .full resultErrNicheWord ∗
        ptsTo (outPtr + 8#64) .full (final32.drop 8)) ∗
        ptsTo (outPtr + 0x20#64) .full (outInit480.drop 32) ⊢ _
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _
        (ptsTo_macErr_entails_spqrErrorOwn (outPtr + 8#64)
          (add_ofNat_bound (n1 := 8) (n2 := 0x18) (by omega)) hfin_drop_len hfin_drop0))) ?_
      sep_perm
    have hek_ent :=
      ptsTo_ekDecBuckets_entails_sortedSetSliceOwn m.Block 16 (sp0 + 0x200#64) (by omega)
    sep_rw [hek_ent]
    have hdrop := deps.drop_sorted_set16_ok (sp0 + 0x200#64) ekDec.pts pa sa (by decide)
    have hpure_drop :
        sp0 + 0x200#64 = sp0 + 0x200#64 ∧ (sp0 + 0x200#64).toNat + 0x180 ≤ 2 ^ 64 :=
      ⟨rfl, by omega⟩
    sym_call hdrop
    have hsimd4 := hsimd3.step_cs hcs
    refine reaches_unpack_call_exists fun pa1 hpa1 => ?_
    have hek_tail_bupd :
        (ptsToUninit (sp0 + 0x200#64) 0x180 ∗
          ptsTo ((sp0 + 0x200#64) + 0x180#64) .full (leBytes64 576#64 ++ [0#8] ++ pad7Ek)) ⊢
          |==> ptsToUninit (sp0 + 0x200#64) 0x190 := by
      have hb := Entails.trans
        (sepConj_mono_right _ (ptsTo_uninit_of_full ((sp0 + 0x200#64) + 0x180#64)
          (leBytes64 576#64 ++ [0#8] ++ pad7Ek)))
        (bupd_frame_l (ptsToUninit (sp0 + 0x200#64) 0x180) _)
      have hl16 : (leBytes64 576#64 ++ [0#8] ++ pad7Ek).length = 16 := by
        rw [List.length_append, List.length_append, leBytes64_len, List.length_singleton, hpad7_ek]
      rw [hl16, ptsToUninit_remerge_eq (outCap := 0x190) (by decide) rfl (by decide)] at hb
      exact hb
    apply reaches_perm_tail
    · refine reaches_bupd_tail
        (StackBelow sp0 stackCap ∗
          NoHdrRecvHdrResOwn (F := F) m.Block outPtr .full (.error (.err .macVerifyFailed)) ∗
          (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
          SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
          PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
          m.Heap pa1 sa ∗
          ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
          ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
          ptsTo (sp0 + 0x20#64) .full auth48 ∗
          ptsTo (sp0 + 0x390#64) .full scratch80_fin ∗ R)
        hek_tail_bupd ?_
      apply reaches_perm_tail
      · apply no_hdr_cleanup_4ac_reaches hpl hcode deps sp0 macPtr hdrFullPtr mac hdrFull hdrFullCap
          dec' pa1 sa stackCap hsp_al hdec_bnd hmac_le hmac_nz hhf_le hhf_cap hhf_nz hhf_bnd
          hsn_dealloc hsn_drop
          (NoHdrRecvHdrResOwn (F := F) m.Block outPtr .full (.error (.err .macVerifyFailed)) ∗
            ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
            ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
            ptsTo (sp0 + 0x20#64) .full auth48 ∗
            ptsToUninit (sp0 + 0x200#64) 0x190 ∗
            ptsTo (sp0 + 0x390#64) .full scratch80_fin ∗ R)
        · rfl
        · exact hx22_3
        · exact hx23_3
        · exact hx20_3
        · exact hx21_3
        · intro rb5 pa2 hsp5 hsimd5 hpa2
          apply reaches_perm_tail
          · refine reaches_bupd_tail
              (StackBelow sp0 stackCap ∗
                NoHdrRecvHdrResOwn (F := F) m.Block outPtr .full (.error (.err .macVerifyFailed)) ∗
                m.Heap pa2 sa ∗ R)
              (stack5_bupd_exit sp0 (b8 := leBytes64 macKeyPtr) (b10 := leBytes64 hdrFullPtr)
                (b20 := auth48) (leBytes64_len _) (leBytes64_len _) hauth48_len hscr'_len) ?_
            apply reaches_perm_tail
            · exact hcont rb5 pa2 hsp5
                (hsimd4.step_simd hsimd5) (Nat.le_trans hpa1 hpa2)
            · sep_perm
          · sep_perm
      · sep_perm
    · sep_rw [hout_err]; sep_perm
  -- Continuation at `0x460` (after `hdr` and `rootKey` are freed):
  have hat460 :
      ∀ rb2 : MachineRegs,
        rb2.sp = sp0 → SimdEq rb rb2 → rb2.x19 = outPtr → rb2.x20 = BitVec.ofNat 64 hdrFullCap →
        rb2.x21 = hdrFullPtr → rb2.x22 = BitVec.ofNat 64 mac.length →
        rb2.x23 = macPtr → rb2.x26 = sp0 + 0x390#64 →
        Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x460#64)
          (ctx ∗ regsOwn rb2 ∗ StackBelow sp0 stackCap ∗ baseMid ∗
            SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr auth.macKey ∗
            m.Heap pa sa ∗ R)
          post := by
    intro rb2 hsp2 hsimd2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx26_2
    dsimp only [baseMid]
    have hrb2_eq : rb2 = { rb2 with sp := sp0 } := by cases rb2; dsimp only at hsp2; subst hsp2; rfl
    rw [hrb2_eq]
    sym_steps
    have hx1_mcap :
        word64OfBytesLE (readSlice auth48 24 8) 0 = BitVec.ofNat 64 macKeyCap :=
      readSlice_auth48_24 rootCap rootPtr auth.rootKey.length macKeyCap macKeyPtr auth.macKey.length
    by_cases hmc0 : macKeyCap = 0
    · subst hmc0
      sym_branch hbr_mc
      · have hbuf0 : SpqrByteVecBufOwn m.Block 0 macKeyPtr auth.macKey = emp := rfl
        rw [hbuf0]
        apply reaches_perm_tail
        · apply hat474 _
          · rfl
          · exact hsimd2.trans_rfl
          · exact hx19_2
          · exact hx20_2
          · exact hx21_2
          · exact hx22_2
          · exact hx23_2
          · exact hx26_2
        · dsimp only [baseMid]; sep_perm
      · exfalso; rw [hx1_mcap] at hbr_mc; simp at hbr_mc
    · have hmc_nz : BitVec.ofNat 64 macKeyCap ≠ 0#64 := by
        intro hz
        have hto := congrArg BitVec.toNat hz
        rw [toNat_ofNat_lt (by omega)] at hto
        change macKeyCap = 0 at hto; omega
      sym_branch hbr_mc
      · exfalso; rw [hx1_mcap] at hbr_mc; exact hmc_nz (beq_iff_eq.mp hbr_mc)
      · apply reaches_perm_tail
        · refine reaches_bupd_tail
            (StackBelow sp0 stackCap ∗ baseMid ∗ m.Heap pa sa ∗ R)
            (spqrByteVecBufOwn_dealloc_bupd m.Block hmc0 hm_le hm_bnd) ?_
          dsimp only [baseMid]
          sym_steps
          have hdealloc := deps.dealloc_no_refund_ok macKeyPtr macKeyCap pa sa
          have hpure_free :
              word64OfBytesLE (readSlice (leBytes64 macKeyPtr) 0 8) 0 = macKeyPtr ∧
                macKeyPtr ≠ 0#64 :=
            ⟨readSlice_leBytes64_0 macKeyPtr, hm_nz⟩
          sym_call hdealloc
          let hc_mfree := hcs
          apply reaches_perm_tail
          · apply hat474 _
            · rfl
            · exact (hsimd2.step_cs hc_mfree).trans_rfl
            · exact hx19_2
            · exact hx20_2
            · exact hx21_2
            · exact hx22_2
            · exact hx23_2
            · exact hx26_2
          · dsimp only [baseMid]; sep_perm
        · dsimp only [baseMid]; sep_perm
  -- Entry at `0x434`: free `hdrPtr` (`64` B), then check `rootCap` at `0x444..0x45c`:
  have hhdr_bupd : ptsTo hdrPtr .full hdr ⊢ |==> ptsToUninit hdrPtr 64 := by
    rw [← hhdr64]; exact ptsTo_uninit_of_full hdrPtr hdr
  apply reaches_perm_tail
  · refine reaches_bupd_tail
      (StackBelow sp0 stackCap ∗ m.Block hdrPtr 64 ∗ baseMid ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr auth.macKey ∗
        m.Heap pa sa ∗ R)
      hhdr_bupd ?_
    dsimp only [baseMid]
    have hrb_sp : rb = { rb with sp := sp0 } := by cases rb; dsimp only at hsp; subst hsp; rfl
    rw [hrb_sp]
    sym_steps
    have hdealloc0 := deps.dealloc_no_refund_ok hdrPtr 64 pa sa
    have hpure_free0 : rb.x25 = hdrPtr ∧ hdrPtr ≠ 0#64 := ⟨hx25, hhdr_nz⟩
    sym_call hdealloc0
    let hc_hfree := hcs
    sym_steps
    have hx1_rcap :
        word64OfBytesLE (readSlice auth48 0 8) 0 = BitVec.ofNat 64 rootCap :=
      readSlice_auth48_0 rootCap rootPtr auth.rootKey.length _
    by_cases hrc0 : rootCap = 0
    · subst hrc0
      sym_branch hbr_rc
      · have hbuf0 : SpqrByteVecBufOwn m.Block 0 rootPtr auth.rootKey = emp := rfl
        rw [hbuf0]
        apply reaches_perm_tail
        · apply hat460 _
          · rfl
          · exact ((SimdEq.refl rb).step_cs hc_hfree).trans_rfl
          · exact hx19
          · exact hx20
          · rfl
          · exact hx22
          · exact hx23
          · rfl
        · dsimp only [baseMid]; sep_perm
      · exfalso; rw [hx1_rcap] at hbr_rc; simp at hbr_rc
    · have hrc_nz : BitVec.ofNat 64 rootCap ≠ 0#64 := by
        intro hz
        have hto := congrArg BitVec.toNat hz
        rw [toNat_ofNat_lt (by omega)] at hto
        change rootCap = 0 at hto; omega
      sym_branch hbr_rc
      · exfalso; rw [hx1_rcap] at hbr_rc; exact hrc_nz (beq_iff_eq.mp hbr_rc)
      · apply reaches_perm_tail
        · refine reaches_bupd_tail
            (StackBelow sp0 stackCap ∗ baseMid ∗
              SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr auth.macKey ∗
              m.Heap pa sa ∗ R)
            (spqrByteVecBufOwn_dealloc_bupd m.Block hrc0 hr_le hr_bnd) ?_
          dsimp only [baseMid]
          sym_steps
          have hdealloc1 := deps.dealloc_no_refund_ok rootPtr rootCap pa sa
          have hpure_free1 :
              word64OfBytesLE (readSlice auth48 8 8) 0 = rootPtr ∧ rootPtr ≠ 0#64 :=
            ⟨readSlice_auth48_8 rootCap rootPtr auth.rootKey.length _, hr_nz⟩
          sym_call hdealloc1
          let hc_rfree := hcs
          apply reaches_perm_tail
          · apply hat460 _
            · rfl
            · exact (((SimdEq.refl rb).step_cs hc_hfree).step_cs hc_rfree).trans_rfl
            · exact hx19
            · exact hx20
            · rfl
            · exact hx22
            · exact hx23
            · rfl
          · dsimp only [baseMid]; sep_perm
        · dsimp only [baseMid]; sep_perm
  · dsimp only [baseMid]; sep_perm

end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrErr
