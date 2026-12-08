/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs

/-!
# `static_init_tls` Tail (`+0xb0 .. +0x1a0`) & `tlsLibcOut` Helpers (`StartupCli.StaticInitTlsTailTid`)

Tail symbolic execution (`+0xb0 .. +0x1a0`) of `init_tlsAtom` (`static_init_tls` / `__init_tls`)
calling `__copy_tls` and `initTpTidSpec`, plus `tlsLibcSetup` / `tlsLibcOut` slice lemmas for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTailTid

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails AbiCallOk Reaches MachineRegs StackBelow ptsTo
  tpidrOwn regsOwn sepConj_left_comm sepExists_intro ptsTo_split_slice word64OfBytesLE_leBytes64)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded BssDataAtomInit)
open VerifiedLibraries.MuslRust (init_tlsAtom main_tlsAtom main_tlsAtomId builtin_tlsAtom
  builtin_tlsAtomId default_stacksizeAtom libcAtom sysinfoAtom mainTlsModuleBytes
  mainTlsModuleBytes_def copyTlsRustTdBs copyTlsRustTdBs_length copyTlsRustSpec)
open VerifiedLibraries.MuslRust.Pure (builtinTlsBytes pthreadPrefixBytes copyTlsTd8 copyTlsTp8
  staticInitTls_size_pad_zero staticInitTls_offset_mask_zero)
open VerifiedLibraries.MuslRust.StaticInitTlsInternal (readSlice8_curPhdr_eq_leBytes64
  recombine_phdr_slice StaticTlsFramePreserved framePreserved_of_mk with_cur_regs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (tlsLibcSetup tlsLibcOut initTpTidSpec
  staticInitTlsTidSpec)

/-! ## 1. `tlsLibcSetup` / `tlsLibcOut` Byte-Slice Helpers -/

theorem tlsLibcSetup_length (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    (tlsLibcSetup mainTlsAddr libcBs).length = libcAtom.size := by
  unfold tlsLibcSetup
  have hcsz : libcAtom.size = 104 := rfl
  have h1 : (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)).length = 104 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [hlen, hcsz, AtomSep.Pure.leBytes64_length]; decide), hlen, hcsz]
  have h2 :
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)) 0x28 (leBytes64 1#64)).length = 104 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [h1, AtomSep.Pure.leBytes64_length]; decide), h1]
  rw [AtomSep.Pure.writeSlice_length
    (by rw [h2, List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; decide), h2, hcsz]

theorem tlsLibcOut_length (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    (tlsLibcOut mainTlsAddr libcBs).length = libcAtom.size := by
  unfold tlsLibcOut
  have hs := tlsLibcSetup_length mainTlsAddr hlen
  have hcsz : libcAtom.size = 104 := rfl
  rw [AtomSep.Pure.writeSlice_length (by rw [hs, hcsz]; decide), hs]

theorem tlsLibcOut_disjoint_slices (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    AtomSep.Pure.readSlice (tlsLibcOut mainTlsAddr libcBs) 2 2 =
      AtomSep.Pure.readSlice libcBs 2 2 ∧
    AtomSep.Pure.readSlice (tlsLibcOut mainTlsAddr libcBs) 8 8 =
      AtomSep.Pure.readSlice libcBs 8 8 ∧
    AtomSep.Pure.readSlice (tlsLibcOut mainTlsAddr libcBs) 0x30 8 =
      AtomSep.Pure.readSlice libcBs 0x30 8 := by
  have hlen' : libcBs.length = 104 := hlen
  let s1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)
  let s2 := AtomSep.Pure.writeSlice s1 0x28 (leBytes64 1#64)
  let s3 := AtomSep.Pure.writeSlice s2 0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)
  have hs1 : s1.length = 104 := by
    dsimp only [s1]; rw [AtomSep.Pure.writeSlice_length (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide), hlen']
  have hs2 : s2.length = 104 := by
    dsimp only [s2]; rw [AtomSep.Pure.writeSlice_length (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide), hs1]
  have hs3 : s3.length = 104 := tlsLibcSetup_length mainTlsAddr hlen
  have hp16 : (leBytes64 0x140#64 ++ leBytes64 8#64).length = 16 := by
    rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
  unfold tlsLibcOut tlsLibcSetup
  change AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) 2 2 = _ ∧
    AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) 8 8 = _ ∧
    AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) 0x30 8 = _
  refine ⟨?_, ?_, ?_⟩
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (by decide)]
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (by decide)]
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (by decide)]
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]

private theorem pack_stacksize_out (pl : LinkPlacement) (bs : List (BitVec 8))
    (hlen : bs.length = default_stacksizeAtom.size) :
    ptsTo (pl.symAddr "__default_stacksize") .full bs ⊢
      ∃ₛ stackSzOut,
        ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut := by
  refine Entails.trans ?_
    (sepExists_intro
      (fun stackSzOut =>
        ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)
      bs)
  sep_frame

private theorem size_pad_sub_zero {tdataVaddr : BitVec 64} (halign : tdataVaddr.toNat % 8 = 0) :
    (0#64 - (0x50#64 + tdataVaddr)) &&& 7#64 = 0#64 := by
  rw [BitVec.zero_sub]; exact staticInitTls_size_pad_zero halign

private theorem offset_mask_zero_7 {tdataVaddr : BitVec 64} (halign : tdataVaddr.toNat % 8 = 0) :
    (tdataVaddr - 0x10#64) &&& 7#64 = 0#64 :=
  staticInitTls_offset_mask_zero halign

private theorem take_append_exact {xs ys : List (BitVec 8)} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).take n = xs := by
  rw [List.take_append_of_le_length (by omega), ← h, List.take_length]

private theorem drop_append_exact {xs ys : List (BitVec 8)} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  rw [List.drop_append_of_le_length (by omega), ← h, List.drop_length, List.nil_append]

private theorem writeSlices_six_words {b0 b1 b2 b3 b4 b5 : List (BitVec 8)}
    (h0 : b0.length = 8) (h1 : b1.length = 8) (h2 : b2.length = 8)
    (h3 : b3.length = 8) (h4 : b4.length = 8) (h5 : b5.length = 8) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice (b0 ++ b0 ++ b0 ++ b0 ++ b0 ++ b0) 8 (b1 ++ b2))
          32 b4)
        24 b3)
      40 b5 = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 := by
  have hs1 : AtomSep.Pure.writeSlice (b0 ++ b0 ++ b0 ++ b0 ++ b0 ++ b0) 8 (b1 ++ b2) =
      b0 ++ b1 ++ b2 ++ b0 ++ b0 ++ b0 := by
    unfold AtomSep.Pure.writeSlice
    rw [show b0 ++ b0 ++ b0 ++ b0 ++ b0 ++ b0 = b0 ++ (b0 ++ b0 ++ b0 ++ b0 ++ b0) by simp [List.append_assoc],
        take_append_exact h0,
        show b0 ++ (b0 ++ b0 ++ b0 ++ b0 ++ b0) = (b0 ++ b0 ++ b0) ++ (b0 ++ b0 ++ b0) by simp [List.append_assoc],
        show 8 + (b1 ++ b2).length = 24 by simp [h1, h2],
        drop_append_exact (by simp [h0] : (b0 ++ b0 ++ b0).length = 24)]
    simp only [List.append_assoc]
  have hs2 : AtomSep.Pure.writeSlice (b0 ++ b1 ++ b2 ++ b0 ++ b0 ++ b0) 32 b4 =
      b0 ++ b1 ++ b2 ++ b0 ++ b4 ++ b0 := by
    unfold AtomSep.Pure.writeSlice
    rw [show b0 ++ b1 ++ b2 ++ b0 ++ b0 ++ b0 = (b0 ++ b1 ++ b2 ++ b0) ++ (b0 ++ b0) by simp [List.append_assoc],
        take_append_exact (by simp [h0, h1, h2] : (b0 ++ b1 ++ b2 ++ b0).length = 32),
        show (b0 ++ b1 ++ b2 ++ b0) ++ (b0 ++ b0) = (b0 ++ b1 ++ b2 ++ b0 ++ b0) ++ b0 by simp [List.append_assoc],
        show 32 + b4.length = 40 by simp [h4],
        drop_append_exact (by simp [h0, h1, h2] : (b0 ++ b1 ++ b2 ++ b0 ++ b0).length = 40)]
  have hs3 : AtomSep.Pure.writeSlice (b0 ++ b1 ++ b2 ++ b0 ++ b4 ++ b0) 24 b3 =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b0 := by
    unfold AtomSep.Pure.writeSlice
    rw [show b0 ++ b1 ++ b2 ++ b0 ++ b4 ++ b0 = (b0 ++ b1 ++ b2) ++ (b0 ++ b4 ++ b0) by simp [List.append_assoc],
        take_append_exact (by simp [h0, h1, h2] : (b0 ++ b1 ++ b2).length = 24),
        show (b0 ++ b1 ++ b2) ++ (b0 ++ b4 ++ b0) = (b0 ++ b1 ++ b2 ++ b0) ++ (b4 ++ b0) by simp [List.append_assoc],
        show 24 + b3.length = 32 by simp [h3],
        drop_append_exact (by simp [h0, h1, h2] : (b0 ++ b1 ++ b2 ++ b0).length = 32)]
    simp only [List.append_assoc]
  have hs4 : AtomSep.Pure.writeSlice (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b0) 40 b5 =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 := by
    unfold AtomSep.Pure.writeSlice
    rw [take_append_exact (by simp [h0, h1, h2, h3, h4] : (b0 ++ b1 ++ b2 ++ b3 ++ b4).length = 40),
        show 40 + b5.length = 48 by simp [h5],
        List.drop_eq_nil_of_le (by simp [h0, h1, h2, h3, h4]), List.append_nil]
  rw [hs1, hs2, hs3, hs4]

private theorem writeSlices_mainTls_eq (tdataVaddr : BitVec 64) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
            (leBytes64 tdataVaddr ++ leBytes64 0x30#64))
          32 (leBytes64 8#64))
        24 (leBytes64 0x50#64))
      40 (leBytes64 0x10#64) = mainTlsModuleBytes tdataVaddr := by
  have hrep48 : List.replicate 48 0#8 =
      leBytes64 0#64 ++ leBytes64 0#64 ++ leBytes64 0#64 ++
        leBytes64 0#64 ++ leBytes64 0#64 ++ leBytes64 0#64 := by decide
  rw [hrep48, mainTlsModuleBytes_def]
  exact writeSlices_six_words (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)
    (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)
    (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)

private theorem tlsLibcSetup_slices (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    AtomSep.Pure.readSlice (tlsLibcSetup mainTlsAddr libcBs) 0x10 16 =
      leBytes64 mainTlsAddr ++ leBytes64 0x140#64 ∧
    AtomSep.Pure.readSlice (tlsLibcSetup mainTlsAddr libcBs) 0x20 8 = leBytes64 8#64 ∧
    AtomSep.Pure.readSlice (tlsLibcSetup mainTlsAddr libcBs) 0x28 8 = leBytes64 1#64 := by
  have hlen' : libcBs.length = 104 := hlen
  let s1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)
  let s2 := AtomSep.Pure.writeSlice s1 0x28 (leBytes64 1#64)
  let s3 := AtomSep.Pure.writeSlice s2 0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)
  have hs1 : s1.length = 104 := by
    dsimp only [s1]; rw [AtomSep.Pure.writeSlice_length (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide), hlen']
  have hs2 : s2.length = 104 := by
    dsimp only [s2]; rw [AtomSep.Pure.writeSlice_length (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide), hs1]
  have hp16 : (leBytes64 0x140#64 ++ leBytes64 8#64).length = 16 := by
    rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
  have hsplit16 : AtomSep.Pure.readSlice s3 0x10 16 =
      AtomSep.Pure.readSlice s3 0x10 8 ++ AtomSep.Pure.readSlice s3 0x18 8 := by
    unfold AtomSep.Pure.readSlice; rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop]
  have hr10 : AtomSep.Pure.readSlice s3 0x10 8 = leBytes64 mainTlsAddr := by
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]
    have hsame := AtomSep.Pure.readSlice_writeSlice_same (bs := libcBs) (off := 0x10)
      (patch := leBytes64 mainTlsAddr) (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide)
    rwa [AtomSep.Pure.leBytes64_length] at hsame
  have hr18_16 : AtomSep.Pure.readSlice s3 0x18 16 = leBytes64 0x140#64 ++ leBytes64 8#64 := by
    dsimp only [s3]
    have hsame := AtomSep.Pure.readSlice_writeSlice_same (bs := s2) (off := 0x18)
      (patch := leBytes64 0x140#64 ++ leBytes64 8#64) (by rw [hs2, hp16]; decide)
    rwa [hp16] at hsame
  have hr18_split : AtomSep.Pure.readSlice s3 0x18 16 =
      AtomSep.Pure.readSlice s3 0x18 8 ++ AtomSep.Pure.readSlice s3 0x20 8 := by
    unfold AtomSep.Pure.readSlice; rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop]
  have hr18 : AtomSep.Pure.readSlice s3 0x18 8 = leBytes64 0x140#64 := by
    have ht := congrArg (List.take 8) hr18_16
    rw [hr18_split, take_append_exact (by
      unfold AtomSep.Pure.readSlice
      exact List.length_take_of_le (by rw [List.length_drop, show s3.length = 104 from
        tlsLibcSetup_length mainTlsAddr hlen]; decide)),
      take_append_exact (AtomSep.Pure.leBytes64_length _)] at ht
    exact ht
  have hr20 : AtomSep.Pure.readSlice s3 0x20 8 = leBytes64 8#64 := by
    have hd := congrArg (List.drop 8) hr18_16
    rw [hr18_split, drop_append_exact (by
      unfold AtomSep.Pure.readSlice
      exact List.length_take_of_le (by rw [List.length_drop, show s3.length = 104 from
        tlsLibcSetup_length mainTlsAddr hlen]; decide)),
      drop_append_exact (AtomSep.Pure.leBytes64_length _)] at hd
    exact hd
  have hr28 : AtomSep.Pure.readSlice s3 0x28 8 = leBytes64 1#64 := by
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]
    have hsame := AtomSep.Pure.readSlice_writeSlice_same (bs := s1) (off := 0x28)
      (patch := leBytes64 1#64) (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide)
    rwa [AtomSep.Pure.leBytes64_length] at hsame
  change AtomSep.Pure.readSlice s3 0x10 16 = _ ∧
    AtomSep.Pure.readSlice s3 0x20 8 = _ ∧ AtomSep.Pure.readSlice s3 0x28 8 = _
  rw [hsplit16, hr10, hr18]; exact ⟨rfl, hr20, hr28⟩

/-! ## 2. Tail (`+0xb0 .. +0x1a0`) Calling `__copy_tls` & `__init_tp` -/

private theorem static_init_tls_tid_at_0xec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (rb0 rb : MachineRegs) (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8)) (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs stackSzCur libcBs : List (BitVec 8)) (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcopy : ∀ (libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false))
        ctx (copyTlsRustSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
          .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false))
        ctx (initTpTidSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 16 ≤ rb0.sp.toNat)
    (hf : StaticTlsFramePreserved rb0 rb)
    (hx2 : rb.x2 = Arm64.Obj.pageOf (pl.atomAddr main_tlsAtomId))
    (hx3 : rb.x3 = tdataVaddr)
    (hx4 : rb.x4 = Arm64.Obj.pageOf (pl.symAddr "__libc"))
    (hx5 : rb.x5 = 8#64) (hx6 : rb.x6 = 0x50#64)
    (htdata_align : tdataVaddr.toNat % 8 = 0) (htdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64)
    (htdata_len : tdataBytes.length = 48) (hmain_ne : pl.atomAddr main_tlsAtom.id ≠ 0#64)
    (hbuiltin_bound : (pl.atomAddr builtin_tlsAtom.id).toNat + builtinTlsBytes ≤ 2 ^ 64)
    (hstack_len : stackSzCur.length = default_stacksizeAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size) (hsys_len : sysinfoBs.length = sysinfoAtom.size) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0xec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 16#64) 80 ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo tdataVaddr tdataDq tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
        ptsTo (pl.symAddr "__libc") .full
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtom.id)))
            0x28 (leBytes64 1#64)) ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        ptsTo (pl.atomAddr main_tlsAtom.id) .full
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
              (leBytes64 tdataVaddr ++ leBytes64 0x30#64))
            32 (leBytes64 8#64)) ∗
        BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜AtomSep.CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 96 ∗
          (staticInitTlsTidSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
            auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
            stackSzBs libcBs sysinfoDq sysinfoBs).post rb0 rb') := by
  have _ := hcode; have _ := hsp0; have _ := hsp_bound; have _ := hstack_len
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hlibc_cur_len :
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtom.id)))
        0x28 (leBytes64 1#64)).length = 104 := by
    have h1 : (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtom.id))).length = 104 := by
      rw [AtomSep.Pure.writeSlice_length (by rw [hlibc_len', AtomSep.Pure.leBytes64_length]; decide), hlibc_len']
    rw [AtomSep.Pure.writeSlice_length (by rw [h1, AtomSep.Pure.leBytes64_length]; decide), h1]
  have hmain_cur_len :
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
          (leBytes64 tdataVaddr ++ leBytes64 0x30#64))
        32 (leBytes64 8#64)).length = 48 := by
    have h1 : (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
        (leBytes64 tdataVaddr ++ leBytes64 0x30#64)).length = 48 := by
      rw [AtomSep.Pure.writeSlice_length
        (by rw [List.length_replicate, List.length_append, AtomSep.Pure.leBytes64_length,
          AtomSep.Pure.leBytes64_length]; decide), List.length_replicate]
    rw [AtomSep.Pure.writeSlice_length (by rw [h1, AtomSep.Pure.leBytes64_length]; decide), h1]
  have hmain_cur3_len :
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
            (leBytes64 tdataVaddr ++ leBytes64 0x30#64))
          32 (leBytes64 8#64))
        24 (leBytes64 0x50#64)).length = 48 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [hmain_cur_len, AtomSep.Pure.leBytes64_length]; decide), hmain_cur_len]
  unfold StaticTlsFramePreserved at hf
  have hsp_cur : rb.sp = rb0.sp - 16#64 := hf.sp_eq
  have hregs : regsOwn rb =
      regsOwn { rb with x2 := Arm64.Obj.pageOf (pl.atomAddr main_tlsAtomId), x3 := tdataVaddr,
                        x4 := Arm64.Obj.pageOf (pl.symAddr "__libc"),
                        x5 := 8#64, x6 := 0x50#64, sp := rb0.sp - 16#64 } := by
    rw [← hx2, ← hx3, ← hx4, ← hx5, ← hx6, ← hsp_cur]
  rw [hregs]
  dsimp only [BssDataAtomInit, main_tlsAtom, builtin_tlsAtom] at hlibc_cur_len ⊢
  sym_steps 9
  simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
    AtomSep.Pure.pageOf_add_lo12Of, size_pad_sub_zero htdata_align,
    offset_mask_zero_7 htdata_align, BitVec.zero_add]
  sym_steps 6
  simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
    AtomSep.Pure.pageOf_add_lo12Of]
  sym_steps
  rw [writeSlices_mainTls_eq tdataVaddr]
  have hsetup_fold :
      AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtomId)))
          0x28 (leBytes64 1#64))
        0x18 (leBytes64 0x140#64 ++ leBytes64 8#64) =
      tlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs := rfl
  rw [hsetup_fold]
  have hsetup_len := tlsLibcSetup_length (pl.atomAddr main_tlsAtom.id) hlibc_len
  have ⟨hs10, hs20, hs28⟩ := tlsLibcSetup_slices (pl.atomAddr main_tlsAtom.id) hlibc_len
  have htdata_le : tdataVaddr.toNat ≤ 2 ^ 64 - 48 := by omega
  have hcopy_pre :
      (pl.atomAddr builtin_tlsAtomId).toNat + builtinTlsBytes ≤ 2 ^ 64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      tdataVaddr.toNat ≤ 2 ^ 64 - 48 ∧
      tdataBytes.length = 48 ∧
      (tlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs).length = libcAtom.size ∧
      AtomSep.Pure.readSlice (tlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs) 0x10 16 =
        leBytes64 (pl.atomAddr main_tlsAtom.id) ++ leBytes64 0x140#64 ∧
      AtomSep.Pure.readSlice (tlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs) 0x20 8 =
        leBytes64 8#64 ∧
      AtomSep.Pure.readSlice (tlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs) 0x28 8 =
        leBytes64 1#64 :=
    ⟨hbuiltin_bound, hmain_ne, htdata_le, htdata_len, hsetup_len, hs10, hs20, hs28⟩
  sym_call (hcopy (tlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs))
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = copyTlsTd8 (pl.atomAddr builtin_tlsAtomId) ∧
      (copyTlsTd8 (pl.atomAddr builtin_tlsAtomId)).toNat + pthreadPrefixBytes ≤ 2 ^ 64 ∧
      copyTlsTp8 (pl.atomAddr builtin_tlsAtomId) =
        copyTlsTd8 (pl.atomAddr builtin_tlsAtomId) + 0xc8#64 ∧
      (copyTlsTp8 (pl.atomAddr builtin_tlsAtomId)).toNat % 8 = 0)
    (by sep_cancel)
  rintro ⟨hx0_td, htd_bound, htp_eq_td, htp_mod8⟩
  have htd_len : (copyTlsRustTdBs (pl.atomAddr builtin_tlsAtomId)).length = pthreadPrefixBytes :=
    copyTlsRustTdBs_length _
  have hinit_pre :
      (copyTlsTd8 (pl.atomAddr builtin_tlsAtomId)).toNat + pthreadPrefixBytes ≤ 2 ^ 64 ∧
      (copyTlsRustTdBs (pl.atomAddr builtin_tlsAtomId)).length = pthreadPrefixBytes ∧
      (tlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs).length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size :=
    ⟨htd_bound, htd_len, hsetup_len, hsys_len⟩
  conv => arg 3; rw [hx0_td]
  sym_call (hinit_tp
    (copyTlsRustTdBs (pl.atomAddr builtin_tlsAtomId))
    (tlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs))
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel)
  intro hx0_zero
  conv => arg 3; rw [hx0_zero, ← htp_eq_td]
  sym_steps 2
  sym_stack_free
  sep_apply pack_stacksize_out
  have hout_fold :
      AtomSep.Pure.writeSlice (tlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs) 0 [1#8] =
        tlsLibcOut (pl.atomAddr main_tlsAtom.id) libcBs := rfl
  rw [hout_fold]
  dsimp only [staticInitTlsTidSpec]
  sym_ret

theorem static_init_tls_tid_at_0xb0
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (rb0 rb : MachineRegs) (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8)) (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs stackSzCur libcBs : List (BitVec 8)) (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcopy : ∀ (libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false))
        ctx (copyTlsRustSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
          .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false))
        ctx (initTpTidSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 16 ≤ rb0.sp.toNat)
    (hf : StaticTlsFramePreserved rb0 rb)
    (hx3 : rb.x3 = 0#64) (hx6 : rb.x6 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx))
    (hphdr_pos : 0 < phdrAddr.toNat) (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64) (htls_lt : tlsIdx < phnum.toNat)
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64)
    (htdata_align : tdataVaddr.toNat % 8 = 0) (htdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64)
    (htdata_len : tdataBytes.length = 48) (hmain_ne : pl.atomAddr main_tlsAtom.id ≠ 0#64)
    (hbuiltin_bound : (pl.atomAddr builtin_tlsAtom.id).toNat + builtinTlsBytes ≤ 2 ^ 64)
    (hstack_len : stackSzCur.length = default_stacksizeAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size) (hsys_len : sysinfoBs.length = sysinfoAtom.size) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0xb0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 16#64) 80 ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo tdataVaddr tdataDq tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜AtomSep.CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 96 ∗
          (staticInitTlsTidSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
            auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
            stackSzBs libcBs sysinfoDq sysinfoBs).post rb0 rb') := by
  have _ := hcode
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have htls_ne_zero : phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) ≠ 0#64 := by
    intro hz; have ht := congrArg BitVec.toNat hz
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at ht
    change phdrAddr.toNat + 56 * tlsIdx = 0 at ht; omega
  have hcur_len : (AtomSep.Pure.readSlice phdrBytes (56 * tlsIdx) 56).length = 56 :=
    AtomSep.Pure.readSlice_length (by omega)
  rw [ptsTo_split_slice (base := phdrAddr) (dq := phdrDq) (fullBs := phdrBytes)
      (off := 56 * tlsIdx) (width := 56) (by omega) (by omega)]
  generalize htls_eq : phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) = tlsPhdr at hx6 htls_ne_zero ⊢
  have hregs : regsOwn rb = regsOwn { rb with x3 := 0#64, x6 := tlsPhdr } := by rw [← hx3, ← hx6]
  rw [hregs]
  dsimp only [BssDataAtomInit, main_tlsAtom, builtin_tlsAtom]
  sym_steps 1
  sym_branch hcbz6
  · exfalso; rw [beq_iff_eq] at hcbz6; exact htls_ne_zero hcbz6
  · sym_steps 4
    simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
      AtomSep.Pure.pageOf_add_lo12Of]
    rw [readSlice8_curPhdr_eq_leBytes64 (bs := phdrBytes) (off := 56 * tlsIdx) (sub := 0x10)
        (by decide) (by omega), word64OfBytesLE_leBytes64, htls_vaddr]
    sym_steps 3
    rw [readSlice8_curPhdr_eq_leBytes64 (bs := phdrBytes) (off := 56 * tlsIdx) (sub := 0x20)
        (by decide) (by omega), word64OfBytesLE_leBytes64, htls_filesz]
    sym_steps 2
    rw [readSlice8_curPhdr_eq_leBytes64 (bs := phdrBytes) (off := 56 * tlsIdx) (sub := 0x30)
        (by decide) (by omega), word64OfBytesLE_leBytes64, htls_align]
    have hm1_len :
        (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
          (leBytes64 tdataVaddr ++ leBytes64 0x30#64)).length = 48 := by
      rw [AtomSep.Pure.writeSlice_length
        (by rw [List.length_replicate, List.length_append, AtomSep.Pure.leBytes64_length,
          AtomSep.Pure.leBytes64_length]; decide), List.length_replicate]
    have hl1_len :
        (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtomId))).length = 104 := by
      rw [AtomSep.Pure.writeSlice_length (by rw [hlibc_len', AtomSep.Pure.leBytes64_length]; decide), hlibc_len']
    sym_steps 3
    rw [readSlice8_curPhdr_eq_leBytes64 (bs := phdrBytes) (off := 56 * tlsIdx) (sub := 0x28)
        (by decide) (by omega), word64OfBytesLE_leBytes64, htls_memsz]
    sym_steps 1
    subst htls_eq
    sep_apply (Entails.of_eq (recombine_phdr_slice phdrAddr phdrDq phdrBytes (56 * tlsIdx) (by omega) (by omega)))
    rw [sepConj_left_comm]
    conv => arg 3; arg 2; rw [sepConj_left_comm]
    apply with_cur_regs; intro rb_next
    refine Reaches.mono_pre ?_
      (static_init_tls_tid_at_0xec onExit pl ctx rb0 rb_next
        oldTp phdrAddr phnum tdataVaddr tlsIdx
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
        stackSzBs stackSzCur libcBs sysinfoDq sysinfoBs
        hcode hcopy hinit_tp hsp0 hsp_bound (framePreserved_of_mk hf)
        rfl rfl rfl rfl rfl
        htdata_align htdata_bound htdata_len hmain_ne hbuiltin_bound
        hstack_len hlibc_len hsys_len)
    dsimp only [BssDataAtomInit, main_tlsAtom, builtin_tlsAtom]
    sep_cancel

end LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTailTid
