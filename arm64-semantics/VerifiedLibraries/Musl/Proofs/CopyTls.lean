/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces

/-!
# Musl `__copy_tls` Zero-`PT_TLS` Proof (`VerifiedLibraries.Musl.Proofs.CopyTls`)

Verifies `copy_tlsAtom` (`__copy_tls(mem)`) on the static zero-`PT_TLS` state where
`libc` (`__libc`) holds:
- `tls_head = 0#64` at `__libc + 0x10`,
- `tls_size = tlsSize` (`0xe0 ≤ tlsSize.toNat ≤ 0x150`) at `__libc + 0x18`,
- `tls_align = 8#64` at `__libc + 0x20`,
- `tls_cnt = 0#64` at `__libc + 0x28`.

Because `tls_head = 0#64`, `cbz x21` at `+0x40` jumps directly to `+0x7c` (with zero `memcpy`
dependency), stores `0#64` at `dtv = mem + (tlsSize - 8#64)`, stores `dtv` at `td + 0xc0` where
`td = Pure.copyTlsTd8 mem`, and returns `x0 = td` while splitting the `336`-byte `mem` buffer so
the `200`-byte thread descriptor `ptsTo td .full tdBs` is exposed directly for `__init_tp`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open Carbon
open Carbon.ObjLink

/-- Prefix padding bytes `[mem, td)` (`pad = (Pure.copyTlsPad8 mem).toNat` bytes) preserved by
    `__copy_tls(mem)`. -/
def copyTlsPrefixBs (mem : BitVec 64) (memBs : List (BitVec 8)) : List (BitVec 8) :=
  memBs.take (Pure.copyTlsPad8 mem).toNat

/-- `200`-byte thread-descriptor slice `[td, td + 0xc8)` produced by `__copy_tls(mem)` on the
    zero-`PT_TLS` path (with `td->dtv = mem + (tlsSize - 8#64)` stored at `+0xc0`). -/
def copyTlsTdBs (mem tlsSize : BitVec 64) (memBs : List (BitVec 8)) : List (BitVec 8) :=
  Carbon.Pure.writeSlice ((memBs.drop (Pure.copyTlsPad8 mem).toNat).take 200) 192
    (leBytes64 (mem + (tlsSize - 8#64)))

/-- Trailing bytes `[td + 0xc8, mem + 0x150)` (`336 - pad - 200` bytes, containing the zeroed DTV
    header at `mem + (tlsSize - 8#64)`) after `__copy_tls(mem)`. -/
def copyTlsSuffixBs (mem tlsSize : BitVec 64) (memBs : List (BitVec 8)) : List (BitVec 8) :=
  let pad := (Pure.copyTlsPad8 mem).toNat
  let gap := (tlsSize.toNat - 8) - (pad + 200)
  let r2 := (memBs.drop pad).drop 200
  r2.take gap ++ (leBytes64 0#64 ++ (r2.drop gap).drop 8)

/-- AAPCS64 contract for `__copy_tls(mem)` on the zero-`PT_TLS` static binary state. -/
@[expose] def copyTlsZeroSpec (pl : LinkPlacement) (tlsSize : BitVec 64)
    (memBs : List (BitVec 8)) (libcDq : Dfrac) (libcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      memBs.length = Pure.builtinTlsBytes ∧
      0xe0 ≤ tlsSize.toNat ∧
      tlsSize.toNat ≤ Pure.builtinTlsBytes ∧
      libcBs.length = libcAtom.size ∧
      Carbon.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
      Carbon.Pure.readSlice libcBs 0x18 16 = leBytes64 tlsSize ++ leBytes64 8#64 ∧
      Carbon.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64⌝ ∗
    ptsTo rb.x0 .full memBs ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs
  post := fun rb rb' =>
    let mem := rb.x0
    let pad := (Pure.copyTlsPad8 mem).toNat
    let td := Pure.copyTlsTd8 mem
    ⌜rb'.x0 = td ∧
      td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      (copyTlsPrefixBs mem memBs).length = pad ∧
      (copyTlsTdBs mem tlsSize memBs).length = Pure.pthreadPrefixBytes ∧
      (copyTlsSuffixBs mem tlsSize memBs).length =
        Pure.builtinTlsBytes - pad - Pure.pthreadPrefixBytes⌝ ∗
    ptsTo mem .full (copyTlsPrefixBs mem memBs) ∗
    ptsTo td .full (copyTlsTdBs mem tlsSize memBs) ∗
    ptsTo (td + 0xc8#64) .full (copyTlsSuffixBs mem tlsSize memBs) ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs

theorem copyTlsZeroSpec_frameX16 (pl : LinkPlacement) (tlsSize : BitVec 64)
    (memBs : List (BitVec 8)) (libcDq : Dfrac) (libcBs : List (BitVec 8)) :
    (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem copyTlsZeroSpec_frameX30 (pl : LinkPlacement) (tlsSize : BitVec 64)
    (memBs : List (BitVec 8)) (libcDq : Dfrac) (libcBs : List (BitVec 8)) :
    (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem bv64_sub8_eq_ofNat {tlsSize : BitVec 64} (hlo : 8 ≤ tlsSize.toNat) :
    tlsSize - 8#64 = BitVec.ofNat 64 (tlsSize.toNat - 8) := by
  have heq : BitVec.ofNat 64 (tlsSize.toNat - 8) + 8#64 = tlsSize := by
    apply BitVec.eq_of_toNat_eq
    have hlt : tlsSize.toNat < 2 ^ 64 := tlsSize.isLt
    have hsub_lt : tlsSize.toNat - 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt, h8,
      Nat.sub_add_cancel hlo, Nat.mod_eq_of_lt hlt]
  conv => lhs; rw [← heq]
  exact BitVec.add_sub_cancel _ _

private theorem ofNat64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem x19_eq_copyTlsTd8 {c : BitVec 64} (hc : c = -0xc8#64) (mem : BitVec 64) :
    mem + (7#64 &&& (c - mem)) = Pure.copyTlsTd8 mem := by
  rw [hc, BitVec.and_comm]
  rfl

private theorem x20_eq_dtv (mem tlsSize : BitVec 64) :
    (mem + tlsSize) - 8#64 = mem + (tlsSize - 8#64) := by
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem ptsTo_split_at {base : BitVec 64} {bs : List (BitVec 8)} (k : Nat)
    (hk : k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take k) ∗
        ptsTo (base + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  have h1 : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have htl : (bs.take k).length = k := List.length_take_of_le hk
  have hdl : (bs.drop k).length = bs.length - k := List.length_drop
  conv => lhs; rw [h1]
  rw [ptsTo_append (by rw [htl, hdl]; omega), htl]

private theorem split_mem_for_copyTls (mem tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (hlen : memBs.length = Pure.builtinTlsBytes)
    (hlo : 0xe0 ≤ tlsSize.toNat)
    (hhi : tlsSize.toNat ≤ Pure.builtinTlsBytes) :
    let pad := (Pure.copyTlsPad8 mem).toNat
    let td := Pure.copyTlsTd8 mem
    let dtvOff := tlsSize.toNat - 8
    let gap := dtvOff - (pad + 200)
    let dtv := mem + (tlsSize - 8#64)
    let r1 := memBs.drop pad
    let r2 := r1.drop 200
    let r3 := r2.drop gap
    ptsTo mem .full memBs =
      (ptsTo mem .full (memBs.take pad) ∗
        ptsTo td .full (r1.take 200) ∗
        ptsTo (td + 200#64) .full (r2.take gap) ∗
        ptsTo dtv .full (r3.take 8) ∗
        ptsTo (dtv + 8#64) .full (r3.drop 8)) := by
  have h336 : Pure.builtinTlsBytes = 336 := rfl
  have h336_le : 336 ≤ 2 ^ 64 := by decide
  have hpad_lt : (Pure.copyTlsPad8 mem).toNat < 8 := Pure.copyTlsPad8_toNat_lt mem
  let pad := (Pure.copyTlsPad8 mem).toNat
  let dtvOff := tlsSize.toNat - 8
  let gap := dtvOff - (pad + 200)
  have htd_addr : mem + BitVec.ofNat 64 pad = Pure.copyTlsTd8 mem := by
    unfold Pure.copyTlsTd8
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hdtv_addr :
      (Pure.copyTlsTd8 mem + 200#64) + BitVec.ofNat 64 gap = mem + (tlsSize - 8#64) := by
    rw [← htd_addr, bv64_sub8_eq_ofNat (by omega)]
    have hc200 : (200#64 : BitVec 64) = BitVec.ofNat 64 200 := rfl
    have hsum : pad + (200 + gap) = dtvOff := by omega
    rw [hc200, BitVec.add_assoc, ofNat64_add 200 gap, BitVec.add_assoc, ofNat64_add pad (200 + gap), hsum]
  dsimp only
  rw [ptsTo_split_at (bs := memBs) pad (by omega) (by omega), htd_addr]
  have hr1_len : (memBs.drop pad).length = 336 - pad := by rw [List.length_drop]; omega
  rw [ptsTo_split_at (bs := memBs.drop pad) 200 (by omega) (by omega)]
  have hr2_len : ((memBs.drop pad).drop 200).length = 336 - pad - 200 := by
    rw [List.length_drop, hr1_len]
  rw [ptsTo_split_at (bs := (memBs.drop pad).drop 200) gap (by omega) (by omega), hdtv_addr]
  have hr3_len : (((memBs.drop pad).drop 200).drop gap).length = 336 - dtvOff := by
    rw [List.length_drop, hr2_len]; omega
  rw [ptsTo_split_at (bs := ((memBs.drop pad).drop 200).drop gap) 8 (by omega) (by omega)]

private theorem join_suffix_after_copyTls (mem tlsSize : BitVec 64)
    (gapBs dtvBs tailBs : List (BitVec 8))
    (hlo : 0xe0 ≤ tlsSize.toNat)
    (hhi : tlsSize.toNat ≤ Pure.builtinTlsBytes)
    (hgap : gapBs.length = (tlsSize.toNat - 8) - ((Pure.copyTlsPad8 mem).toNat + 200))
    (hdtv : dtvBs.length = 8)
    (htail : tailBs.length = 336 - tlsSize.toNat) :
    (ptsTo (Pure.copyTlsTd8 mem + 200#64) .full gapBs ∗
      ptsTo (mem + (tlsSize - 8#64)) .full dtvBs ∗
      ptsTo ((mem + (tlsSize - 8#64)) + 8#64) .full tailBs) =
      ptsTo (Pure.copyTlsTd8 mem + 0xc8#64) .full (gapBs ++ (dtvBs ++ tailBs)) := by
  have h336 : Pure.builtinTlsBytes = 336 := rfl
  have h336_le : 336 ≤ 2 ^ 64 := by decide
  have hpad_lt : (Pure.copyTlsPad8 mem).toNat < 8 := Pure.copyTlsPad8_toNat_lt mem
  let pad := (Pure.copyTlsPad8 mem).toNat
  let dtvOff := tlsSize.toNat - 8
  let gap := dtvOff - (pad + 200)
  have htd_addr : mem + BitVec.ofNat 64 pad = Pure.copyTlsTd8 mem := by
    unfold Pure.copyTlsTd8
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hdtv_addr :
      (Pure.copyTlsTd8 mem + 200#64) + BitVec.ofNat 64 gapBs.length = mem + (tlsSize - 8#64) := by
    rw [hgap, ← htd_addr, bv64_sub8_eq_ofNat (by omega)]
    have hc200 : (200#64 : BitVec 64) = BitVec.ofNat 64 200 := rfl
    have hsum : pad + (200 + gap) = dtvOff := by omega
    rw [hc200, BitVec.add_assoc, ofNat64_add 200 gap, BitVec.add_assoc, ofNat64_add pad (200 + gap), hsum]
  have hdtv8 : (mem + (tlsSize - 8#64)) + BitVec.ofNat 64 dtvBs.length =
      (mem + (tlsSize - 8#64)) + 8#64 := by
    rw [hdtv]
  rw [← hdtv8, ← ptsTo_append (by omega)]
  rw [← hdtv_addr, ← ptsTo_append (by rw [List.length_append]; omega)]

private theorem readSlice16_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold Carbon.Pure.readSlice
  rw [List.drop_zero]
  exact List.take_of_length_le (by rw [List.length_append, length_leBytes64, length_leBytes64]; decide)

/-- General `copy_tlsAtom` zero-`PT_TLS` contract parameterized over any persistent context `ctx`. -/
theorem copy_tls_zero_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl) :
    AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id) ctx
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) := by
  have _ := hcode
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [copyTlsZeroSpec]
  apply Reaches.assert_pure
    (φ := rb.x0.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      memBs.length = Pure.builtinTlsBytes ∧
      0xe0 ≤ tlsSize.toNat ∧
      tlsSize.toNat ≤ Pure.builtinTlsBytes ∧
      libcBs.length = libcAtom.size ∧
      Carbon.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
      Carbon.Pure.readSlice libcBs 0x18 16 = leBytes64 tlsSize ++ leBytes64 8#64 ∧
      Carbon.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64)
    (by sep_cancel)
  rintro ⟨hmem_bound, hmem_len, htls_lo, htls_hi, hlibc_len, hlibc16, hlibc24, hlibc40⟩
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have h336 : Pure.builtinTlsBytes = 336 := rfl
  have hc8 : Pure.pthreadPrefixBytes = 200 := rfl
  have ⟨hpad_lt, htd_toNat, htd_end_le, _, _⟩ := Pure.copyTls_builtin_bounds hmem_bound
  have htd_bound : (Pure.copyTlsTd8 rb.x0).toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 := by
    omega
  let pad := (Pure.copyTlsPad8 rb.x0).toNat
  let dtvOff := tlsSize.toNat - 8
  let gap := dtvOff - (pad + 200)
  have htd0_len : ((memBs.drop pad).take 200).length = 200 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hdtv0_len : ((((memBs.drop pad).drop 200).drop gap).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop, List.length_drop, List.length_drop]; omega)
  have hsplit := split_mem_for_copyTls rb.x0 tlsSize memBs hmem_len htls_lo htls_hi
  dsimp only at hsplit
  sym_stack_alloc 48
  -- Split `ptsTo rb.x0 .full memBs` before execution so `dtv` and `td + 0xc0` hit exact bases
  have hpre_split :
      (StackBelow (rb.sp - 48#64) 0 ∗ ptsToUninit (rb.sp - 48#64) 48 ∗
        ctx ∗ regsOwn rb ∗
        (⌜rb.x0.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
            memBs.length = Pure.builtinTlsBytes ∧
            0xe0 ≤ tlsSize.toNat ∧
            tlsSize.toNat ≤ Pure.builtinTlsBytes ∧
            libcBs.length = libcAtom.size ∧
            Carbon.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
            Carbon.Pure.readSlice libcBs 0x18 16 = leBytes64 tlsSize ++ leBytes64 8#64 ∧
            Carbon.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64⌝ ∗
          ptsTo rb.x0 .full memBs ∗
          ptsTo (pl.symAddr "__libc") libcDq libcBs)) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 48#64) 0 ∗ ptsToUninit (rb.sp - 48#64) 48 ∗
        ptsTo rb.x0 .full (memBs.take pad) ∗
        ptsTo (Pure.copyTlsTd8 rb.x0) .full ((memBs.drop pad).take 200) ∗
        ptsTo (Pure.copyTlsTd8 rb.x0 + 200#64) .full (((memBs.drop pad).drop 200).take gap) ∗
        ptsTo (rb.x0 + (tlsSize - 8#64)) .full ((((memBs.drop pad).drop 200).drop gap).take 8) ∗
        ptsTo ((rb.x0 + (tlsSize - 8#64)) + 8#64) .full ((((memBs.drop pad).drop 200).drop gap).drop 8) ∗
        ptsTo (pl.symAddr "__libc") libcDq libcBs) := by
    rw [hsplit]
    sep_cancel
  apply Reaches.mono_pre hpre_split
  -- `0x00 .. 0x20`: save callee-saved regs and load `tls_size`, `tls_align`, `tls_cnt`, `tls_head`
  sym_steps 8
  simp only [hlibc16, hlibc24, hlibc40,
    word64OfBytesLE_append_leBytes64_zero,
    word64OfBytesLE_append_leBytes64_eight,
    word64OfBytesLE_leBytes64]
  -- `0x24 .. 0x40`: compute `dtv` (`x20`) and `td` (`x19`), take `cbz x21, 0x7c` (`x21 = 0#64`)
  sym_steps
  rw [x19_eq_copyTlsTd8 _ rb.x0]; rotate_left; · rfl
  rw [x20_eq_dtv rb.x0 tlsSize]
  -- `0x7c .. 0x90`: store `0` at `dtv`, store `dtv` at `td + 0xc0`, restore regs, `ret`
  sym_steps
  sym_stack_free
  -- Re-join `[td + 200, dtv) ++ [dtv, dtv + 8) ++ [dtv + 8, mem + 336)`
  simp only [readSlice16_leBytes64_pair,
    word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight,
    word64OfBytesLE_leBytes64]
  have hgap_len : (((memBs.drop pad).drop 200).take gap).length = (tlsSize.toNat - 8) - (pad + 200) :=
    List.length_take_of_le (by rw [List.length_drop, List.length_drop]; omega)
  have htail_len : ((((memBs.drop pad).drop 200).drop gap).drop 8).length = 336 - tlsSize.toNat := by
    rw [List.length_drop, List.length_drop, List.length_drop, List.length_drop]; omega
  have hjoin := join_suffix_after_copyTls rb.x0 tlsSize
    (((memBs.drop pad).drop 200).take gap) (leBytes64 0#64)
    ((((memBs.drop pad).drop 200).drop gap).drop 8)
    htls_lo htls_hi hgap_len (length_leBytes64 _) htail_len
  sep_apply hjoin
  have hfold_pre : memBs.take pad = copyTlsPrefixBs rb.x0 memBs := rfl
  have hfold_td :
      Carbon.Pure.writeSlice ((memBs.drop pad).take 200) 192 (leBytes64 (rb.x0 + (tlsSize - 8#64))) =
        copyTlsTdBs rb.x0 tlsSize memBs := rfl
  have hfold_suf :
      ((memBs.drop pad).drop 200).take gap ++
          (leBytes64 0#64 ++ (((memBs.drop pad).drop 200).drop gap).drop 8) =
        copyTlsSuffixBs rb.x0 tlsSize memBs := rfl
  rw [hfold_pre, hfold_td, hfold_suf]
  have hpre_len : (copyTlsPrefixBs rb.x0 memBs).length = pad := by
    unfold copyTlsPrefixBs; exact List.length_take_of_le (by omega)
  have htd_out_len : (copyTlsTdBs rb.x0 tlsSize memBs).length = Pure.pthreadPrefixBytes := by
    unfold copyTlsTdBs
    rw [Carbon.Pure.writeSlice_length (by rw [htd0_len, length_leBytes64]; decide)]
    exact htd0_len
  have hsuf_len :
      (copyTlsSuffixBs rb.x0 tlsSize memBs).length =
        Pure.builtinTlsBytes - pad - Pure.pthreadPrefixBytes := by
    rw [← hfold_suf, List.length_append, List.length_append, hgap_len, length_leBytes64, htail_len]
    omega
  sym_ret

/-- Concrete `copy_tlsAtom` zero-`PT_TLS` contract. -/
theorem copy_tls_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id)
      (CodeAtomLoaded copy_tlsAtom pl)
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) :=
  copy_tls_zero_ok_of_ctx onExit pl (CodeAtomLoaded copy_tlsAtom pl)
    tlsSize memBs libcDq libcBs Entails.rfl

@[fn_spec "__copy_tls"]
theorem copy_tls_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8))
    (hsym : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id) :
    AbiCallOk onExit (pl.symAddr "__copy_tls")
      (CodeAtomLoaded copy_tlsAtom pl)
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) := by
  rw [hsym]
  exact copy_tls_zero_atom_ok onExit pl tlsSize memBs libcDq libcBs

end VerifiedLibraries.Musl

end
