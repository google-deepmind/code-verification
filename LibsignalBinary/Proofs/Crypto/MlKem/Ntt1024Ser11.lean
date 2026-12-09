/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11Aux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import GeneratedLean.CryptoAtoms
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase

/-!
# Kyber-1024 NEON `compress_11 + serialize_11` Loop (`Ntt1024Ser11`)

Proves the byte-identical `476`-byte (`0x1dc`-byte) `16`-iteration NEON `compress_11 + serialize_11`
loop shared by `kyber_encapsulate` (`+0x8460..+0x863c`) and `kyber_decapsulate`
(`+0xbdc4..+0xbfa0`), writing `352` bytes equal to `compressAndEncode 11 f` at `dstPtr`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Reaches SepPersistent regsOwn MachineRegs
  ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Poly bytesToPoly16 compressAndEncode)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  dup8x16 PolyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonCompress8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncodeChunkVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  shiftPl codeAtomLoaded_subslice_noRelocs uninitSlots dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (
  reaches_keep_ctx_subslice reaches_drop_sub shiftPl_addr_zero shiftPl_addr_off
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase (
  polyBounded16_imp_compress_bounds chunkPrefixBytes
  ptsTo_chunkPrefixBytes_snoc ptsToUninit_init_chunks uninitSlots_step_stride
  ptsTo_focus_slice32 word128_readSlice32_lo word128_readSlice32_hi
  compressChunkVec_flatten_eq_compressAndEncode
  atomsep_cmltZero8h_eq atomsep_add8h_eq
  atomsep_shl4s_eq atomsep_ushr4s_eq atomsep_sqdmulh4s_eq atomsep_trn1_8h_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11Aux (
  ser11LoopAtom ser11LoopAtom_len ser11LoopAtom_norel ser11LoopAtom_align
  ser11LoopAtom_dec_bytes_eq ser11ChunkAt ser11ChunkAt_length
  mask_bic_0x07ffffff_128_eq mask_bic_0x07ff_128_eq
  ser11_compress_eq neonCompress8h_11_mask cmp352_bne_lt15 cmp352_bne_eq15
  ser11Clobbered ser11Pack_obj
)

export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11Aux (
  ser11LoopAtom ser11LoopAtom_len ser11LoopAtom_norel ser11LoopAtom_align
)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11Aux (
  ser11ChunkAt ser11Clobbered
)

set_option maxHeartbeats 400000 in
private theorem ser11Loop_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {inPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 512)
    (hv8 : rb0.simd.v8 = 0x0000000000000000ffff000000000000#128)
    (hv9 : rb0.simd.v9 = 0x00000000000000000000ffff0000ffff#128)
    (hv10 : rb0.simd.v10 = 0x0000000000000000fffffff9fffffff6#128)
    (hv11 : rb0.simd.v11 = 0x0000000000000000fffffffe00000000#128)
    (hv12 : rb0.simd.v12 = 0x00000000000000000007040100060300#128)
    (hv20 : rb0.simd.v20 = dup8x16 3329#16)
    (hv21 : rb0.simd.v21 = dup4x32 0x07fff800#32)
    (hv22 : rb0.simd.v22 = dup4x32 1664#32)
    (hv23 : rb0.simd.v23 = dup4x32 10321340#32)
    (hrb : ser11Clobbered rb0 rb (BitVec.ofNat 64 (22 * c))
      (inPtr + BitVec.ofNat 64 (32 * c + 16)) dstPtr)
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      ser11Clobbered rb0 rb' (BitVec.ofNat 64 (22 * (c + 1)))
        (inPtr + BitVec.ofNat 64 (32 * (c + 1) + 16)) dstPtr →
      Reaches onExit (plSub.atomAddr ser11LoopAtom.id + 0#64)
        (CodeAtomLoaded ser11LoopAtom plSub ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗
          ptsTo dstPtr .full (chunkPrefixBytes (ser11ChunkAt bs) (c + 1)) ∗
          uninitSlots dstPtr (22 * (c + 1)) 22 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      ser11Clobbered rb0 rb' 0x160#64 (inPtr + 528#64) dstPtr →
      Reaches onExit (plSub.atomAddr ser11LoopAtom.id + 0x1dc#64)
        (CodeAtomLoaded ser11LoopAtom plSub ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗
          ptsTo dstPtr .full (chunkPrefixBytes (ser11ChunkAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr ser11LoopAtom.id + 0#64)
      (CodeAtomLoaded ser11LoopAtom plSub ∗ regsOwn rb ∗ ptsTo inPtr dq bs ∗
        ptsTo dstPtr .full (chunkPrefixBytes (ser11ChunkAt bs) c) ∗
        uninitSlots dstPtr (22 * c) 22 (16 - c) ∗ R) post := by
  rcases hrb with ⟨x0, x1, x2, x3, x10, x11, x12, x13, x14, x15, x16, x17, x18,
    nz, fp, v0, v1, v2, v3, v4, v5, v6, v7, v16, v17, v18, v19, rfl⟩
  have hsl_len : (AtomSep.Pure.readSlice bs (32 * c) 32).length = 32 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hfocus := ptsTo_focus_slice32 inPtr dq bs hbs c hc
  have hoff : inPtr + BitVec.ofNat 64 (32 * c) =
      inPtr + BitVec.ofNat 64 (32 * c + 16 + 18446744073709551600) := by
    have hall : ∀ j : Fin 16,
        BitVec.ofNat 64 (32 * j.val) = BitVec.ofNat 64 (32 * j.val + 16 + 18446744073709551600) := by
      decide
    exact congrArg (inPtr + ·) (hall ⟨c, hc⟩)
  rw [hoff] at hfocus
  have huninit := uninitSlots_step_stride dstPtr 22 c hc
  conv in regsOwn _ => dsimp only; rw [hv8, hv9, hv10, hv11, hv12, hv20, hv21, hv22, hv23]
  conv in ptsTo inPtr dq bs => rw [hfocus]
  conv in uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg ser11LoopAtom ser11LoopAtom_len ser11LoopAtom_norel ser11LoopAtom_align to 0x1c
  conv in regsOwn _ =>
    rw [word128_readSlice32_lo hbs c hc, word128_readSlice32_hi hbs c hc]
  sym_kyber_seg ser11LoopAtom ser11LoopAtom_len ser11LoopAtom_norel ser11LoopAtom_align to 0x94
  set q0In := PolyVec128 (bytesToPoly16 bs) ⟨2 * c, by omega⟩
  set q1In := PolyVec128 (bytesToPoly16 bs) ⟨2 * c + 1, by omega⟩
  let_goal_rb rbMid
  refine AtomSep.Reaches.mono_pre (P' :=
      CodeAtomLoaded ser11LoopAtom plSub ∗ regsOwn rbMid ∗
        ptsToUninit (dstPtr + BitVec.ofNat 64 (22 * c)) 22 ∗
        (ptsTo inPtr dq (bs.take (32 * c)) ∗
         ptsTo (inPtr + BitVec.ofNat 64 (32 * c + 16 + 18446744073709551600)) dq
           (AtomSep.Pure.readSlice bs (32 * c) 32) ∗
         ptsTo (inPtr + BitVec.ofNat 64 (32 * (c + 1))) dq (bs.drop (32 * (c + 1))) ∗
         ptsTo dstPtr .full (chunkPrefixBytes (ser11ChunkAt bs) c) ∗
         uninitSlots dstPtr (22 * (c + 1)) 22 (16 - (c + 1)) ∗ R))
    (by sep_perm) ?_
  refine ser11Pack_obj (rb0 := rb0) (rb := rbMid) (inPtr := inPtr) (dstPtr := dstPtr)
    (nz0 := rbMid.pstate) (cVec0 := neonCompress8h 11 q0In) (cVec1 := neonCompress8h 11 q1In)
    c hc hv8 hv9 hv10 hv11 hv12 (neonCompress8h_11_mask q0In) (neonCompress8h_11_mask q1In) ?_ ?_
  · unfold_local_lets
    simp only [atomsep_cmltZero8h_eq, atomsep_add8h_eq,
      atomsep_shl4s_eq _ 11 (by decide), atomsep_ushr4s_eq _ 5 (by decide),
      atomsep_ushr4s_eq _ 4 (by decide), atomsep_sqdmulh4s_eq, atomsep_trn1_8h_eq,
      mask_bic_0x07ffffff_128_eq, mask_bic_0x07ff_128_eq]
    rw [hv8, hv9, hv10, hv11, hv12, hv20, hv21, hv22, hv23,
        ser11_compress_eq (PolyVec128 (bytesToPoly16 bs) ⟨2 * c, by omega⟩),
        ser11_compress_eq (PolyVec128 (bytesToPoly16 bs) ⟨2 * c + 1, by omega⟩),
        show 32 * c + 16 + 32 = 32 * c + 48 by omega]
  · intro rbAfter hclob hpst
    have hmerge_in := hfocus.symm
    have hchunk_eq : byteEncodeChunkVec 11 (neonCompress8h 11 q0In) (neonCompress8h 11 q1In) =
        ser11ChunkAt bs c := by
      dsimp only [ser11ChunkAt, q0In, q1In]; simp only [Nat.mod_eq_of_lt hc]
    rw [hchunk_eq]
    have hmerge_out := ptsTo_chunkPrefixBytes_snoc dstPtr
      (ser11ChunkAt bs) (ser11ChunkAt_length bs) c (by omega)
    rcases hclob with ⟨x0', x1', x2', x3', x10', x11', x12', x13', x14', x15',
      x16', x17', x18', nz', fp', v0', v1', v2', v3', v4', v5', v6', v7',
      v16', v17', v18', v19', rfl⟩
    dsimp only at hpst; rw [hpst]
    dsimp +zetaDelta only [rbMid]
    sym_branch hbr
    · have hc15 : c < 15 := by
        by_contra hge; have h15 : c = 15 := by omega
        subst h15; exact Bool.false_ne_true (cmp352_bne_eq15.symm.trans hbr)
      sep_rw [hmerge_in]; sep_rw [hmerge_out]
      let_goal_rb rbEnd
      have hnext := htaken hc15 rbEnd
        ⟨rbEnd.x0, rbEnd.x1, rbEnd.x2, rbEnd.x3,
         rbEnd.x10, rbEnd.x11, rbEnd.x12, rbEnd.x13, rbEnd.x14,
         rbEnd.x15, rbEnd.x16, rbEnd.x17, rbEnd.x18, rbEnd.pstate, rbEnd.fpsr,
         rbEnd.simd.v0, rbEnd.simd.v1, rbEnd.simd.v2, rbEnd.simd.v3,
         rbEnd.simd.v4, rbEnd.simd.v5, rbEnd.simd.v6, rbEnd.simd.v7,
         rbEnd.simd.v16, rbEnd.simd.v17, rbEnd.simd.v18, rbEnd.simd.v19, by
           dsimp +zetaDelta only [rbEnd]
           rw [← BitVec.ofNat_add (22 * c) 22,
               show 22 * c + 22 = 22 * (c + 1) by omega,
               show 32 * c + 48 = 32 * (c + 1) + 16 by omega]⟩
      refine AtomSep.Reaches.mono_pre ?_ hnext; sep_perm
    · have hc15 : c = 15 := by
        by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp352_bne_lt15 (by omega)))
      sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
      sep_rw [show uninitSlots dstPtr (22 * (15 + 1)) 22 (16 - (15 + 1)) = AtomSep.emp from rfl]
      let_goal_rb rbEnd
      have hnext := hdone rfl rbEnd
        ⟨rbEnd.x0, rbEnd.x1, rbEnd.x2, rbEnd.x3,
         rbEnd.x10, rbEnd.x11, rbEnd.x12, rbEnd.x13, rbEnd.x14,
         rbEnd.x15, rbEnd.x16, rbEnd.x17, rbEnd.x18, rbEnd.pstate, rbEnd.fpsr,
         rbEnd.simd.v0, rbEnd.simd.v1, rbEnd.simd.v2, rbEnd.simd.v3,
         rbEnd.simd.v4, rbEnd.simd.v5, rbEnd.simd.v6, rbEnd.simd.v7,
         rbEnd.simd.v16, rbEnd.simd.v17, rbEnd.simd.v18, rbEnd.simd.v19, by
           dsimp +zetaDelta only [rbEnd]; rfl⟩
      refine AtomSep.Reaches.mono_pre ?_ hnext; sep_perm

private theorem ser11Loop_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {inPtr dstPtr : BitVec 64} {dq : Dfrac}
      {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 512 →
      rb0.simd.v8 = 0x0000000000000000ffff000000000000#128 →
      rb0.simd.v9 = 0x00000000000000000000ffff0000ffff#128 →
      rb0.simd.v10 = 0x0000000000000000fffffff9fffffff6#128 →
      rb0.simd.v11 = 0x0000000000000000fffffffe00000000#128 →
      rb0.simd.v12 = 0x00000000000000000007040100060300#128 →
      rb0.simd.v20 = dup8x16 3329#16 →
      rb0.simd.v21 = dup4x32 0x07fff800#32 →
      rb0.simd.v22 = dup4x32 1664#32 →
      rb0.simd.v23 = dup4x32 10321340#32 →
      ser11Clobbered rb0 rb (BitVec.ofNat 64 (22 * (15 - m)))
        (inPtr + BitVec.ofNat 64 (32 * (15 - m) + 16)) dstPtr →
      (∀ rb' : MachineRegs,
        ser11Clobbered rb0 rb' 0x160#64 (inPtr + 528#64) dstPtr →
        Reaches onExit (plSub.atomAddr ser11LoopAtom.id + 0x1dc#64)
          (CodeAtomLoaded ser11LoopAtom plSub ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗
            ptsTo dstPtr .full (chunkPrefixBytes (ser11ChunkAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr ser11LoopAtom.id + 0#64)
        (CodeAtomLoaded ser11LoopAtom plSub ∗ regsOwn rb ∗ ptsTo inPtr dq bs ∗
          ptsTo dstPtr .full (chunkPrefixBytes (ser11ChunkAt bs) (15 - m)) ∗
          uninitSlots dstPtr (22 * (15 - m)) 22 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero =>
    intro onExit plSub R rb0 rb inPtr dstPtr dq bs post _hm hbs
      hv8 hv9 hv10 hv11 hv12 hv20 hv21 hv22 hv23 hrb hcont
    exact ser11Loop_step 15 (by decide) hbs hv8 hv9 hv10 hv11 hv12 hv20 hv21 hv22 hv23 hrb
      (fun hlt => absurd hlt (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro onExit plSub R rb0 rb inPtr dstPtr dq bs post hm hbs
      hv8 hv9 hv10 hv11 hv12 hv20 hv21 hv22 hv23 hrb hcont
    exact ser11Loop_step (15 - (m' + 1)) (by omega) hbs hv8 hv9 hv10 hv11 hv12 hv20 hv21 hv22 hv23 hrb
      (fun _ rb' hrb' => by
        rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢
        exact ih (by omega) hbs hv8 hv9 hv10 hv11 hv12 hv20 hv21 hv22 hv23 hrb' hcont)
      (fun heq => by omega)

private theorem ser11Loop_sub_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {atomId : AtomSep.ObjLink.AtomId} {startOff endOff : Nat}
    {ctx R : SepProp} [SepPersistent ctx]
    (hsub : ctx ⊢ CodeAtomLoaded ser11LoopAtom (shiftPl pl (pl.atomAddr atomId + BitVec.ofNat 64 startOff)))
    (hend : startOff + 0x1dc = endOff)
    {rb : MachineRegs} {inPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {f : Poly} {B : Int} {post : BitVec 64 → SepProp}
    (hbs : bs.length = 512) (hf : f.size = 256) (hB : B < 3329)
    (hbnd : PolyBounded16 B (bytesToPoly16 bs)) (hrep : PolyRepresents (bytesToPoly16 bs) f)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = inPtr + 16#64) (hx26 : rb.x26 = dstPtr)
    (hv8 : rb.simd.v8 = 0x0000000000000000ffff000000000000#128)
    (hv9 : rb.simd.v9 = 0x00000000000000000000ffff0000ffff#128)
    (hv10 : rb.simd.v10 = 0x0000000000000000fffffff9fffffff6#128)
    (hv11 : rb.simd.v11 = 0x0000000000000000fffffffe00000000#128)
    (hv12 : rb.simd.v12 = 0x00000000000000000007040100060300#128)
    (hv20 : rb.simd.v20 = dup8x16 3329#16) (hv21 : rb.simd.v21 = dup4x32 0x07fff800#32)
    (hv22 : rb.simd.v22 = dup4x32 1664#32) (hv23 : rb.simd.v23 = dup4x32 10321340#32)
    (hcont : ∀ rb' : MachineRegs, ser11Clobbered rb rb' 0x160#64 (inPtr + 528#64) dstPtr →
      Reaches onExit (pl.atomAddr atomId + BitVec.ofNat 64 endOff)
        (ctx ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗ ptsTo dstPtr .full (compressAndEncode 11 f) ∗ R) post) :
    Reaches onExit (pl.atomAddr atomId + BitVec.ofNat 64 startOff)
      (ctx ∗ (regsOwn rb ∗ ptsTo inPtr dq bs ∗ ptsToUninit dstPtr 352 ∗ R)) post := by
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr atomId + BitVec.ofNat 64 startOff) ser11LoopAtom]
  conv in ptsToUninit _ 352 => change ptsToUninit _ (22 * 16)
  sep_rw [ptsToUninit_init_chunks dstPtr 22 (ser11ChunkAt bs) (by decide)]
  have hloop := ser11Loop_from 15 (onExit := onExit)
    (plSub := shiftPl pl (pl.atomAddr atomId + BitVec.ofNat 64 startOff))
    (R := R ∗ ctx) (rb0 := rb) (rb := rb) (inPtr := inPtr) (dstPtr := dstPtr)
    (dq := dq) (bs := bs) (post := post) (by decide) hbs hv8 hv9 hv10 hv11 hv12 hv20 hv21 hv22 hv23
    ⟨rb.x0, rb.x1, rb.x2, rb.x3, rb.x10, rb.x11, rb.x12, rb.x13, rb.x14,
     rb.x15, rb.x16, rb.x17, rb.x18, rb.pstate, rb.fpsr,
     rb.simd.v0, rb.simd.v1, rb.simd.v2, rb.simd.v3, rb.simd.v4, rb.simd.v5, rb.simd.v6, rb.simd.v7,
     rb.simd.v16, rb.simd.v17, rb.simd.v18, rb.simd.v19, by
       cases rb; dsimp only at hx8 hx9 hx26 ⊢; subst hx8 hx9 hx26; rfl⟩
    (fun rb' hrb' => by
      apply reaches_drop_sub
      unfold ser11ChunkAt
      rw [shiftPl_addr_off pl atomId ser11LoopAtom startOff 0x1dc endOff hend,
          compressChunkVec_flatten_eq_compressAndEncode (Or.inr (Or.inr (Or.inr rfl))) hf
            (polyBounded16_imp_compress_bounds hB hbnd) hrep]
      exact AtomSep.Reaches.mono_pre (by sep_perm) (hcont rb' hrb'))
  exact AtomSep.Reaches.mono_pre (by sep_perm) hloop

/-- `kyber_encapsulate` `+0x8460..+0x863c`: 16-iteration NEON `compress_11 + serialize_11` loop
    writing `352` bytes equal to `compressAndEncode 11 f` at `dstPtr`. -/
theorem enc_ser11_loop_8460 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl)
    {rb : MachineRegs} {inPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {f : Poly} {B : Int} {post : BitVec 64 → SepProp}
    (hbs : bs.length = 512) (hf : f.size = 256) (hB : B < 3329)
    (hbnd : PolyBounded16 B (bytesToPoly16 bs)) (hrep : PolyRepresents (bytesToPoly16 bs) f)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = inPtr + 16#64) (hx26 : rb.x26 = dstPtr)
    (hv8 : rb.simd.v8 = 0x0000000000000000ffff000000000000#128)
    (hv9 : rb.simd.v9 = 0x00000000000000000000ffff0000ffff#128)
    (hv10 : rb.simd.v10 = 0x0000000000000000fffffff9fffffff6#128)
    (hv11 : rb.simd.v11 = 0x0000000000000000fffffffe00000000#128)
    (hv12 : rb.simd.v12 = 0x00000000000000000007040100060300#128)
    (hv20 : rb.simd.v20 = dup8x16 3329#16) (hv21 : rb.simd.v21 = dup4x32 0x07fff800#32)
    (hv22 : rb.simd.v22 = dup4x32 1664#32) (hv23 : rb.simd.v23 = dup4x32 10321340#32)
    (hcont : ∀ rb' : MachineRegs, ser11Clobbered rb rb' 0x160#64 (inPtr + 528#64) dstPtr →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x863c#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗ ptsTo dstPtr .full (compressAndEncode 11 f) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8460#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo inPtr dq bs ∗ ptsToUninit dstPtr 352 ∗ R)) post :=
  ser11Loop_sub_ok (hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x1dc)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel))) rfl
    hbs hf hB hbnd hrep hx8 hx9 hx26 hv8 hv9 hv10 hv11 hv12 hv20 hv21 hv22 hv23 hcont

/-- `kyber_decapsulate` `+0xbdc4..+0xbfa0`: 16-iteration NEON `compress_11 + serialize_11` loop
    writing `352` bytes equal to `compressAndEncode 11 f` at `dstPtr`. -/
theorem dec_ser11_loop_bdc4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {inPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {f : Poly} {B : Int} {post : BitVec 64 → SepProp}
    (hbs : bs.length = 512) (hf : f.size = 256) (hB : B < 3329)
    (hbnd : PolyBounded16 B (bytesToPoly16 bs)) (hrep : PolyRepresents (bytesToPoly16 bs) f)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = inPtr + 16#64) (hx26 : rb.x26 = dstPtr)
    (hv8 : rb.simd.v8 = 0x0000000000000000ffff000000000000#128)
    (hv9 : rb.simd.v9 = 0x00000000000000000000ffff0000ffff#128)
    (hv10 : rb.simd.v10 = 0x0000000000000000fffffff9fffffff6#128)
    (hv11 : rb.simd.v11 = 0x0000000000000000fffffffe00000000#128)
    (hv12 : rb.simd.v12 = 0x00000000000000000007040100060300#128)
    (hv20 : rb.simd.v20 = dup8x16 3329#16) (hv21 : rb.simd.v21 = dup4x32 0x07fff800#32)
    (hv22 : rb.simd.v22 = dup4x32 1664#32) (hv23 : rb.simd.v23 = dup4x32 10321340#32)
    (hcont : ∀ rb' : MachineRegs, ser11Clobbered rb rb' 0x160#64 (inPtr + 528#64) dstPtr →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbfa0#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗ ptsTo dstPtr .full (compressAndEncode 11 f) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbdc4#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo inPtr dq bs ∗ ptsToUninit dstPtr 352 ∗ R)) post :=
  ser11Loop_sub_ok (hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x1dc)
    kyberDecapsNeonAtom_bytes_len ser11LoopAtom_dec_bytes_eq)) rfl
    hbs hf hB hbnd hrep hx8 hx9 hx26 hv8 hv9 hv10 hv11 hv12 hv20 hv21 hv22 hv23 hcont

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11
