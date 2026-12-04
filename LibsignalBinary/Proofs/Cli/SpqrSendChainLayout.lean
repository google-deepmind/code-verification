/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import

/-!
# Context, NEON, & Stack-Slot Packing / Unpacking Helpers for `0x0c00..0x1004` (`Cli.SpqrSendChainLayout`)

Proves `0-sorry` context-extraction wrappers (`memcpy`, `DeallocOk`, `spqrSendCoinsAtom`) and
separation-logic slot packing/unpacking bridges (`SpqrErrorOwn`, `SendResultOwn`, `OptEsSlotAt0c00`,
`MsgSlotAt0c00`, `SplitOptChainPBOwn`, `SplitMsgKeyVecOwn`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendChainLayout

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit Reaches
  ptsTo_append emp_sepConj sepConj_emp sepConj_assoc sepConj_comm
  sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Error EpochSecret Chunk ChainPB Message spqrPolyApi
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn ChunkOwn EpochSecretOwn MessageOwn
  SpqrErrorBytesMatch SpqrErrorOwn ChainPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SendResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk deallocOk_of_runtime
  reaches_forget_ptsTo reaches_merge_uninit reaches_forget_u64
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  SplitOptChainPBOwn SplitMsgKeyVecOwn MsgSlotAt0c00 OptEsSlotAt0c00
)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (ofNat64_ne_niche)

/-! ## 1. Context Extraction (`spqrSendCoinsAtom`, `memcpy`, `DeallocOk`) -/

theorem ctx_spqr_send_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem ctx_memcpy_code {pl : LinkPlacement} {ctx : SepProp}
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans hrt_ctx (by unfold RuntimeLoadedCtx; sep_cancel)

theorem memcpy_uninit_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliSpqrSendPlacement pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (ctx_memcpy_code hrt_ctx) (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

theorem dealloc_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx) :
    DeallocOk pl ctx m m.freeStackNeed :=
  deallocOk_of_runtime m deps.runtime hrt_ctx hm_ctx

/-! ## 2. NEON Slice & `SpqrErrorOwn` / `SendResultOwn` Helpers -/

theorem leBytes64_word64_exact {xs : List (BitVec 8)} (h : xs.length = 8) :
    leBytes64 (word64OfBytesLE xs 0) = xs := by
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

theorem leBytes128_word128_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

theorem merge_u64_pair (p : BitVec 64) (a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rw [show (leBytes64 a).length = 8 by simp] at h
  exact h.symm

/-- Non-spatial + `.rodata` witness of `SpqrErrorOwn` detached from its `24`-byte stack bytes. -/
@[expose] def SpqrErrorRest (err : Error) (bs : List (BitVec 8)) : SepProp :=
  ⌜SpqrErrorBytesMatch bs err⌝ ∗
  match err with
  | .invalidParams msg =>
    ∃ₛ sPtr : BitVec 64,
      let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
      ⌜bs.extract 8 16 = leBytes64 sPtr ∧
        bs.extract 16 24 = leBytes64 (BitVec.ofNat 64 msgBytes.length) ∧
        sPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo sPtr .discarded msgBytes
  | _ => emp

theorem spqrErrorOwn_to_raw24 (ptr : BitVec 64) (err : Error) :
    SpqrErrorOwn ptr .full err ⊢
      ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = 24⌝ ∗ ptsTo ptr .full bs ∗ SpqrErrorRest err bs := by
  unfold SpqrErrorOwn SpqrErrorRest
  apply sepExists_elim; intro bs
  apply pure_sepConj_elim_left; intro ⟨_, hm⟩
  refine Entails.trans ?_ (sepExists_intro _ bs)
  exact pure_sepConj_intro_left hm.1
    (Entails.trans (by cases err <;> dsimp only <;> sep_perm)
      (sepConj_mono_right _ (pure_sepConj_intro_left hm Entails.rfl)))

theorem spqrErrorOwn_of_raw24 (ptr : BitVec 64) (err : Error) (bs : List (BitVec 8))
    (hbnd : ptr.toNat + 0x18 ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗ SpqrErrorRest err bs) ⊢ SpqrErrorOwn ptr .full err := by
  unfold SpqrErrorOwn SpqrErrorRest
  rw [sepConj_comm, sepConj_assoc]
  apply pure_sepConj_elim_left; intro hm
  refine Entails.trans ?_ (sepExists_intro _ bs)
  exact pure_sepConj_intro_left ⟨hbnd, hm⟩ (by cases err <;> dsimp only <;> sep_perm)

theorem sendResultOwn_err_of_raw24 (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (err : Error) (bs24 tail40 : List (BitVec 8))
    (hbnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64) (htail : tail40.length = 40) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsTo (sretPtr + 8#64) .full bs24 ∗
      SpqrErrorRest err bs24 ∗
      ptsTo (sretPtr + 0x20#64) .full tail40) ⊢
    SendResultOwn block sretPtr .full (.error (.err err)) := by
  unfold SendResultOwn
  refine Entails.trans ?_ (sepExists_intro _ tail40)
  refine pure_sepConj_intro_left ⟨hbnd, htail⟩ ?_
  have herr := spqrErrorOwn_of_raw24 (sretPtr + 8#64) err bs24 (by bv_omega)
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    ((ptsTo (sretPtr + 8#64) .full bs24 ∗ SpqrErrorRest err bs24) ∗
     ptsTo (sretPtr + 0x20#64) .full tail40)) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ herr)

theorem sendResultOwn_chainNotAvailable (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (bs23 tail40 : List (BitVec 8))
    (hbnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64) (h23 : bs23.length = 23) (h40 : tail40.length = 40) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsToU8 (sretPtr + 8#64) .full 0x0f#8 ∗
      ptsTo (sretPtr + 9#64) .full bs23 ∗
      ptsTo (sretPtr + 0x20#64) .full tail40) ⊢
    SendResultOwn block sretPtr .full (.error (.err .chainNotAvailable)) := by
  have hm : (ptsToU8 (sretPtr + 8#64) .full 0x0f#8 ∗ ptsTo (sretPtr + 9#64) .full bs23) =
      ptsTo (sretPtr + 8#64) .full (0x0f#8 :: bs23) := by
    have ha := ptsTo_append (addr := sretPtr + 8#64) (dq := .full)
      (bs1 := [0x0f#8]) (bs2 := bs23) (by simp [h23])
    rw [show ([0x0f#8] : List (BitVec 8)).length = 1 from rfl,
        show (sretPtr + 8#64) + 1#64 = sretPtr + 9#64 by bv_omega] at ha
    exact ha.symm
  have hmatch : SpqrErrorBytesMatch (0x0f#8 :: bs23) .chainNotAvailable :=
    ⟨by simp [h23], rfl, trivial⟩
  have hrest : emp ⊢ SpqrErrorRest .chainNotAvailable (0x0f#8 :: bs23) := by
    unfold SpqrErrorRest
    exact pure_sepConj_intro_left hmatch Entails.rfl
  refine Entails.trans (by
    sep_rw [Entails.of_eq hm]
    rw [← emp_sepConj (ptsTo (sretPtr + 0x20#64) .full tail40)]
    sep_rw [hrest]
    sep_perm)
    (sendResultOwn_err_of_raw24 block sretPtr .chainNotAvailable (0x0f#8 :: bs23) tail40 hbnd h40)

/-! ## 3. `OptEsSlotAt0c00` & `MsgSlotAt0c00` Unpacking / Repacking -/

/-- Detached heap/pure residual of `OptEsSlotAt0c00` after copying `[sp + 0x580..0x590)` to `q0`. -/
@[expose] def OptEsMovedRest (block : BitVec 64 → Nat → SepProp)
    (x21 x27 : BitVec 64) (esBs16 : List (BitVec 8)) (optEs : Option EpochSecret) : SepProp :=
  match optEs with
  | none => ⌜x21 = vecNoneNicheWord⌝
  | some es =>
    ∃ₛ cap : Nat,
      ⌜x21 = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
        x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64 ∧
        esBs16 = leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch⌝ ∗
      (if cap = 0 then emp
       else ptsTo x27 .full es.secret ∗
         ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
         block x27 cap)

theorem reaches_unpack_optEsSlot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (sp x21 x27 : BitVec 64) (optEs : Option EpochSecret)
    (hpull : P ⊢ OptEsSlotAt0c00 block sp x21 x27 optEs ∗ R)
    (hk : ∀ esBs16 : List (BitVec 8), esBs16.length = 16 →
      Reaches onExit pc
        (ptsTo (sp + 0x580#64) .full esBs16 ∗
          OptEsMovedRest block x21 x27 esBs16 optEs ∗ R)
        post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hpull ?_
  cases optEs with
  | none =>
    dsimp only [OptEsSlotAt0c00, OptEsMovedRest]
    rw [sepConj_assoc]
    refine Reaches.pure_left fun hx21 => ?_
    refine Reaches.materialize_uninit (sp + 0x580#64) 16 fun esBs16 h16 => ?_
    refine Reaches.mono_pre ?_ (hk esBs16 h16)
    exact sepConj_mono_right _ (pure_sepConj_intro_left hx21 Entails.rfl)
  | some es =>
    dsimp only [OptEsSlotAt0c00, OptEsMovedRest]
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun cap => ?_
    rw [sepConj_assoc]
    refine Reaches.pure_left fun ⟨hx21, hle, hlt, hne, hbnd⟩ => ?_
    let esBs16 := leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch
    have hm := merge_u64_pair (sp + 0x580#64) (BitVec.ofNat 64 es.secret.length) es.epoch
    rw [show (sp + 0x580#64) + 8#64 = sp + 0x588#64 by bv_omega] at hm
    refine Reaches.mono_pre ?_ (hk esBs16 (by simp [esBs16]))
    refine Entails.trans (by
      sep_rw [Entails.of_eq hm]
      sep_perm : _ ⊢ ptsTo (sp + 0x580#64) .full esBs16 ∗
        ((if cap = 0 then emp else ptsTo x27 .full es.secret ∗
            ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
            block x27 cap) ∗ R)) ?_
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    exact pure_sepConj_intro_left ⟨hx21, hle, hlt, hne, hbnd, rfl⟩ Entails.rfl

theorem optEsMoved_to_epochSecretOwn (block : BitVec 64 → Nat → SepProp)
    (dst x21 x27 : BitVec 64) (esBs16 : List (BitVec 8)) (es : EpochSecret)
    (hbnd : dst.toNat + 0x20 ≤ 2 ^ 64) :
    (ptsToU64 dst .full x21 ∗
      ptsToU64 (dst + 8#64) .full x27 ∗
      ptsTo (dst + 16#64) .full esBs16 ∗
      OptEsMovedRest block x21 x27 esBs16 (some es)) ⊢
    EpochSecretOwn block dst .full es := by
  dsimp only [OptEsMovedRest]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ cap : Nat,
      ⌜x21 = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
        x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64 ∧
        esBs16 = leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch⌝ ∗
      (if cap = 0 then emp
       else ptsTo x27 .full es.secret ∗
         ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
         block x27 cap)) ∗
    (ptsToU64 dst .full x21 ∗ ptsToU64 (dst + 8#64) .full x27 ∗
      ptsTo (dst + 16#64) .full esBs16)) ?_
  rw [sepExists_sepConj_left]
  apply sepExists_elim; intro cap
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; intro ⟨hx21, hle, hlt, hne, hcap_bnd, hes16⟩
  subst hx21 hes16
  have hsplit := (merge_u64_pair (dst + 16#64) (BitVec.ofNat 64 es.secret.length) es.epoch).symm
  rw [show (dst + 16#64) + 8#64 = dst + 0x18#64 by bv_omega] at hsplit
  unfold EpochSecretOwn SpqrByteVecOwn RustVecU8Own
  refine pure_sepConj_intro_left hbnd ?_
  refine Entails.trans (by
    sep_rw [Entails.of_eq hsplit]
    sep_perm : _ ⊢
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (dst + 8#64) .full x27 ∗
       ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 es.secret.length) ∗
       (if cap = 0 then emp
        else ptsTo x27 .full es.secret ∗
          ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
          block x27 cap)) ∗
      ptsToU64 (dst + 0x18#64) .full es.epoch) ?_
  refine sepConj_mono_left _ ?_
  simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ x27)
  exact pure_sepConj_intro_left ⟨by bv_omega, hle, hlt, hne, hcap_bnd⟩ (by sep_perm)

/-- Materializes uninitialized padding inside `MsgSlotAt0c00` into a uniform `38`-byte `ptsTo`
together with an exact `MessageOwn` packing continuation at any `48`-byte destination `dst`. -/
theorem reaches_unpack_msgSlot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (sp x22 x24 : BitVec 64) (msg : Message spqrPolyApi)
    (hpull : P ⊢ MsgSlotAt0c00 sp x22 x24 msg ∗ R)
    (hk : ∀ msgBs : List (BitVec 8),
      x22 = msg.epoch →
      msgBs.length = 38 →
      (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
        (ptsToU64 dst .full x22 ∗
          ptsToU8 (dst + 8#64) .full (x24.truncate 8) ∗
          ptsToU8 (dst + 9#64) .full 1#8 ∗
          ptsTo (dst + 0x0a#64) .full msgBs) ⊢
        MessageOwn dst .full msg) →
      Reaches onExit pc (ptsTo (sp + 0x550#64) .full msgBs ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hpull ?_
  unfold MsgSlotAt0c00
  rw [sepConj_assoc]
  refine Reaches.pure_left fun hx22 => ?_
  have hchunk_case : ∀ (tag : BitVec 8) (c : Chunk),
      (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 → ∀ p1 : List (BitVec 8), p1.length = 4 →
        (ptsToU64 dst .full msg.epoch ∗
          ptsToU8 (dst + 8#64) .full tag ∗
          ptsTo (dst + 9#64) .full [1#8] ∗
          ChunkOwn (dst + 0x0a#64) .full c ∗
          ptsTo (dst + 0x2c#64) .full p1) ⊢
        MessageOwn dst .full msg) →
      Reaches onExit pc
        ((⌜x24.truncate 8 = tag⌝ ∗ ChunkOwn (sp + 0x550#64) .full c ∗ ptsToUninit (sp + 0x572#64) 4) ∗ R)
        post := by
    intro tag c hpack
    rw [sepConj_assoc]
    refine Reaches.pure_left fun htag => ?_
    unfold ChunkOwn
    rw [sepConj_assoc, sepConj_assoc]
    refine Reaches.pure_left fun _ => ?_
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ptsToUninit (sp + 0x572#64) 4 ∗
      (ptsTo (sp + 0x550#64) .full c.data.toList ∗
       ptsToU16 ((sp + 0x550#64) + 0x20#64) .full c.index ∗ R)) ?_
    refine Reaches.materialize_uninit (sp + 0x572#64) 4 fun p1 hp1 => ?_
    let cBs := c.data.toList ++ leBytes16 c.index
    have hcBs_len : cBs.length = 34 := by simp [cBs]
    have hm1 : (ptsTo (sp + 0x550#64) .full c.data.toList ∗
        ptsToU16 ((sp + 0x550#64) + 0x20#64) .full c.index) =
        ptsTo (sp + 0x550#64) .full cBs := by
      have ha := ptsTo_append (addr := sp + 0x550#64) (dq := .full)
        (bs1 := c.data.toList) (bs2 := leBytes16 c.index) (by simp)
      rw [show c.data.toList.length = 32 from c.data.2] at ha
      exact ha.symm
    have hm2 : (ptsTo (sp + 0x550#64) .full cBs ∗ ptsTo (sp + 0x572#64) .full p1) =
        ptsTo (sp + 0x550#64) .full (cBs ++ p1) := by
      have ha := ptsTo_append (addr := sp + 0x550#64) (dq := .full)
        (bs1 := cBs) (bs2 := p1) (by simp [hcBs_len, hp1])
      rw [hcBs_len, show (sp + 0x550#64) + 34#64 = sp + 0x572#64 by bv_omega] at ha
      exact ha.symm
    refine Reaches.mono_pre ?_ (hk (cBs ++ p1) hx22 (by simp [hcBs_len, hp1]) fun dst hdst => ?_)
    · refine Entails.trans (by sep_perm : _ ⊢
        ((ptsTo (sp + 0x550#64) .full c.data.toList ∗
          ptsToU16 ((sp + 0x550#64) + 0x20#64) .full c.index) ∗
         ptsTo (sp + 0x572#64) .full p1) ∗ R) ?_
      rw [hm1, hm2]; exact Entails.rfl
    · rw [hx22, htag]
      have hd1 : ptsTo (dst + 0x0a#64) .full (cBs ++ p1) =
          (ptsTo (dst + 0x0a#64) .full cBs ∗ ptsTo (dst + 0x2c#64) .full p1) := by
        have ha := ptsTo_append (addr := dst + 0x0a#64) (dq := .full)
          (bs1 := cBs) (bs2 := p1) (by simp [hcBs_len, hp1])
        rwa [hcBs_len, show (dst + 0x0a#64) + 34#64 = dst + 0x2c#64 by bv_omega] at ha
      have hd2 : ptsTo (dst + 0x0a#64) .full cBs ⊢ ChunkOwn (dst + 0x0a#64) .full c := by
        have ha := ptsTo_append (addr := dst + 0x0a#64) (dq := .full)
          (bs1 := c.data.toList) (bs2 := leBytes16 c.index) (by simp)
        rw [show c.data.toList.length = 32 from c.data.2] at ha
        rw [show cBs = c.data.toList ++ leBytes16 c.index from rfl, ha]
        unfold ChunkOwn
        exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
      refine Entails.trans ?_ (hpack dst hdst p1 hp1)
      rw [hd1]
      change (ptsToU64 dst .full msg.epoch ∗ ptsToU8 (dst + 8#64) .full tag ∗
        ptsTo (dst + 9#64) .full [1#8] ∗
        (ptsTo (dst + 0x0a#64) .full cBs ∗ ptsTo (dst + 0x2c#64) .full p1)) ⊢ _
      sep_rw [hd2]
      sep_perm
  cases hp : msg.payload with
  | none =>
    dsimp only
    rw [sepConj_assoc]
    refine Reaches.pure_left fun htag => ?_
    refine Reaches.materialize_uninit (sp + 0x550#64) 38 fun msgBs h38 => ?_
    refine hk msgBs hx22 h38 fun dst hdst => ?_
    rw [hx22, htag]
    unfold MessageOwn; rw [hp]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ (1#8 :: msgBs))
    refine pure_sepConj_intro_left (by simp [h38]) ?_
    have ha := ptsTo_append (addr := dst + 9#64) (dq := .full)
      (bs1 := [1#8]) (bs2 := msgBs) (by simp [h38])
    rw [show ([1#8] : List (BitVec 8)).length = 1 from rfl,
        show (dst + 9#64) + 1#64 = dst + 0x0a#64 by bv_omega] at ha
    change (ptsToU8 (dst + 8#64) .full 0#8 ∗ ptsTo (dst + 9#64) .full [1#8] ∗
      ptsTo (dst + 0x0a#64) .full msgBs) ⊢ _
    rw [← ha]; sep_perm
  | ct1Ack u =>
    dsimp only
    rw [sepConj_assoc]
    refine Reaches.pure_left fun htag => ?_
    refine Reaches.materialize_uninit (sp + 0x550#64) 38 fun msgBs h38 => ?_
    refine hk msgBs hx22 h38 fun dst hdst => ?_
    rw [hx22, htag]
    unfold MessageOwn; rw [hp]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ (1#8 :: msgBs))
    refine pure_sepConj_intro_left (by simp [h38]) ?_
    have ha := ptsTo_append (addr := dst + 9#64) (dq := .full)
      (bs1 := [1#8]) (bs2 := msgBs) (by simp [h38])
    rw [show ([1#8] : List (BitVec 8)).length = 1 from rfl,
        show (dst + 9#64) + 1#64 = dst + 0x0a#64 by bv_omega] at ha
    change (ptsToU8 (dst + 8#64) .full 4#8 ∗ ptsTo (dst + 9#64) .full [1#8] ∗
      ptsTo (dst + 0x0a#64) .full msgBs) ⊢ _
    rw [← ha]; sep_perm
  | hdr c =>
    dsimp only
    refine hchunk_case 1#8 c fun dst hdst p1 hp1 => ?_
    unfold MessageOwn; rw [hp]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ [1#8])
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left ⟨rfl, hp1⟩ (by sep_perm)
  | ek c =>
    dsimp only
    refine hchunk_case 2#8 c fun dst hdst p1 hp1 => ?_
    unfold MessageOwn; rw [hp]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ [1#8])
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left ⟨rfl, hp1⟩ (by sep_perm)
  | ekCt1Ack c =>
    dsimp only
    refine hchunk_case 3#8 c fun dst hdst p1 hp1 => ?_
    unfold MessageOwn; rw [hp]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ [1#8])
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left ⟨rfl, hp1⟩ (by sep_perm)
  | ct1 c =>
    dsimp only
    refine hchunk_case 5#8 c fun dst hdst p1 hp1 => ?_
    unfold MessageOwn; rw [hp]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ [1#8])
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left ⟨rfl, hp1⟩ (by sep_perm)
  | ct2 c =>
    dsimp only
    refine hchunk_case 6#8 c fun dst hdst p1 hp1 => ?_
    unfold MessageOwn; rw [hp]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ [1#8])
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left ⟨rfl, hp1⟩ (by sep_perm)

/-! ## 4. `SplitOptChainPBOwn` & `SplitMsgKeyVecOwn` Builders -/

theorem splitOptChainPB_none_of_72 (block : BitVec 64 → Nat → SepProp)
    (tailPtr : BitVec 64) (tail : List (BitVec 8)) (h72 : tail.length = 72) :
    ptsTo tailPtr .full tail ⊢
      SplitOptChainPBOwn block vecNoneNicheWord tailPtr none := by
  unfold SplitOptChainPBOwn
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine Entails.trans ?_ (sepExists_intro _ emp)
  rw [sepConj_emp]
  refine pure_sepConj_intro_left ⟨h72, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩ Entails.rfl
  intro dst hdst
  rw [sepConj_emp]
  have ha := ptsTo_append (addr := dst) (dq := .full)
    (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail) (by simp [h72])
  rw [show (leBytes64 vecNoneNicheWord).length = 8 by simp] at ha
  rw [ha]
  unfold OptChainPBOwn
  refine Entails.trans ?_ (sepExists_intro _ tail)
  exact pure_sepConj_intro_left ⟨hdst, h72⟩ Entails.rfl

theorem splitMsgKeyVecOwn_empty (block : BitVec 64 → Nat → SepProp)
    (ptrAddr capAddr : BitVec 64) :
    (ptsToU64 ptrAddr .full 1#64 ∗ ptsToU64 capAddr .full 0#64) ⊢
      SplitMsgKeyVecOwn block ptrAddr capAddr 0#64 [] := by
  unfold SplitMsgKeyVecOwn
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [↓reduceIte, sepConj_emp, List.length_nil]
  exact pure_sepConj_intro_left ⟨by omega, by decide, trivial, by decide, by decide⟩ Entails.rfl

/-- Unpacks `ChainPBOwn` (`0x50` B) into `x25` (`cap` word, `≠ -1#64`) + `72` tail bytes + `H`
ready to form `SplitOptChainPBOwn block x25 tailPtr (some pb)`. -/
theorem chainPBOwn_unpack_split (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) (hbnd : ptr.toNat + 0x50 ≤ 2 ^ 64) :
    ChainPBOwn block ptr .full pb ⊢
      ∃ₛ (x25 : BitVec 64) (tail : List (BitVec 8)) (H : SepProp),
        ⌜tail.length = 72 ∧ x25 ≠ vecNoneNicheWord ∧
          (∀ dst : BitVec 64, dst.toNat + 0x50 ≤ 2 ^ 64 →
            (ptsTo dst .full (leBytes64 x25 ++ tail) ∗ H) ⊢
              OptChainPBOwn block dst .full (some pb))⌝ ∗
        ptsToU64 ptr .full x25 ∗
        ptsTo (ptr + 8#64) .full tail ∗ H := by
  dsimp only [OptChainPBOwn]
  unfold ChainPBOwn
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨_, hle, hcap112, hne, hal, hbuf_bnd⟩
  have hcap63 : cap < 2 ^ 63 := by omega
  have hx25_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := ofNat64_ne_niche hcap63
  have htail_rel : LibsignalBinary.Proofs.Cli.SpqrSendReloc.Relocatable 72 (fun q =>
      ptsToU64 q .full bufPtr ∗
      ptsToU64 (q + 8#64) .full (BitVec.ofNat 64 pb.links.length) ∗
      SpqrByteVecOwn block (q + 16#64) .full pb.nextRoot ∗
      ptsToU64 (q + 40#64) .full pb.currentEpoch ∗
      ptsToU64 (q + 48#64) .full pb.sendEpoch ∗
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.OptChainParamsPBOwn (q + 56#64) .full pb.params ∗
      ptsToU32 (q + 68#64) .full pb.direction) := by
    have r1 := LibsignalBinary.Proofs.Cli.SpqrSendReloc.relocatable_ptsToU64 bufPtr
    have r2 := LibsignalBinary.Proofs.Cli.SpqrSendReloc.relocatable_ptsToU64 (BitVec.ofNat 64 pb.links.length)
    have r3 := LibsignalBinary.Proofs.Cli.SpqrSendReloc.relocatable_spqrByteVecOwn block pb.nextRoot
    have r4 := LibsignalBinary.Proofs.Cli.SpqrSendReloc.relocatable_ptsToU64 pb.currentEpoch
    have r5 := LibsignalBinary.Proofs.Cli.SpqrSendReloc.relocatable_ptsToU64 pb.sendEpoch
    have r6 := LibsignalBinary.Proofs.Cli.SpqrSendReloc.relocatable_optChainParamsPBOwn pb.params
    have r7 := LibsignalBinary.Proofs.Cli.SpqrSendReloc.relocatable_ptsToU32 pb.direction
    have r := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))
    refine LibsignalBinary.Proofs.Cli.SpqrSendReloc.Relocatable.congr (fun q _ => ⟨?_, ?_⟩) r <;> {
      refine Entails.of_eq ?_
      simp only [BitVec.add_assoc]
      rfl }
  let Hbuf : SepProp :=
    if cap = 0 then emp
    else LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112))
        ((cap - pb.links.length) * 112) ∗
       block bufPtr (cap * 112))
  have htail := htail_rel (ptr + 8#64) (by bv_omega)
  dsimp only at htail
  simp only [BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8#64 = 0x10#64 from rfl,
    show (8#64 : BitVec 64) + 16#64 = 0x18#64 from rfl,
    show (8#64 : BitVec 64) + 40#64 = 0x30#64 from rfl,
    show (8#64 : BitVec 64) + 48#64 = 0x38#64 from rfl,
    show (8#64 : BitVec 64) + 56#64 = 0x40#64 from rfl,
    show (8#64 : BitVec 64) + 68#64 = 0x4c#64 from rfl] at htail
  refine Entails.trans (by
    simp only [↓reduceIte]
    sep_perm : _ ⊢
      ((ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
        SpqrByteVecOwn block (ptr + 0x18#64) .full pb.nextRoot ∗
        ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗
        ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
        LibsignalBinary.Proofs.Cli.SpqrSendDefs.OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗
        ptsToU32 (ptr + 0x4c#64) .full pb.direction)) ∗
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ Hbuf)) ?_
  refine Entails.trans (sepConj_mono_left _ htail) ?_
  rw [sepExists_sepConj_left]
  apply sepExists_elim; intro tail
  rw [sepExists_sepConj_left]
  apply sepExists_elim; intro Ht
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; intro ⟨ht72, hpack_tail⟩
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine Entails.trans ?_ (sepExists_intro _ (Ht ∗ Hbuf))
  refine pure_sepConj_intro_left ⟨ht72, hx25_ne, ?_⟩ (by sep_perm)
  intro dst hdst
  have hsplit := ptsTo_append (addr := dst) (dq := .full)
    (bs1 := leBytes64 (BitVec.ofNat 64 cap)) (bs2 := tail) (by simp [ht72])
  rw [show (leBytes64 (BitVec.ofNat 64 cap)).length = 8 by simp] at hsplit
  rw [hsplit]
  have hdst_tail := hpack_tail (dst + 8#64) (by bv_omega)
  simp only [BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8#64 = 0x10#64 from rfl,
    show (8#64 : BitVec 64) + 16#64 = 0x18#64 from rfl,
    show (8#64 : BitVec 64) + 40#64 = 0x30#64 from rfl,
    show (8#64 : BitVec 64) + 48#64 = 0x38#64 from rfl,
    show (8#64 : BitVec 64) + 56#64 = 0x40#64 from rfl,
    show (8#64 : BitVec 64) + 68#64 = 0x4c#64 from rfl] at hdst_tail
  simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hdst, hle, hcap112, hne, hal, hbuf_bnd⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
    ((ptsTo (dst + 8#64) .full tail ∗ Ht) ∗ Hbuf)) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hdst_tail)) ?_
  dsimp only [Hbuf]
  sep_perm

/-! ## 5. `MessageOwn` Forgetting & `72`-Byte `sret` Buffer Splits -/

/-- Forgets a `48`-byte stack-resident `MessageOwn` into `ptsToUninit ptr 0x30`. -/
theorem reaches_forget_messageOwn {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (ptr : BitVec 64) (msg : Message spqrPolyApi) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ MessageOwn ptr .full msg ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 0x30 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  unfold MessageOwn
  rw [sepConj_assoc]
  refine Reaches.pure_left fun _ => ?_
  have hchunk : ∀ (tag : BitVec 8) (c : Chunk),
      Reaches onExit pc
        ((ptsToU64 ptr .full msg.epoch ∗
          (∃ₛ p0 p1 : List (BitVec 8),
            ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
            ptsToU8 (ptr + 8#64) .full tag ∗
            ptsTo (ptr + 9#64) .full p0 ∗
            ChunkOwn (ptr + 0x0a#64) .full c ∗
            ptsTo (ptr + 0x2c#64) .full p1)) ∗ R) post := by
    intro tag c
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      (∃ₛ p0 p1 : List (BitVec 8),
        ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
        ptsToU8 (ptr + 8#64) .full tag ∗
        ptsTo (ptr + 9#64) .full p0 ∗
        ChunkOwn (ptr + 0x0a#64) .full c ∗
        ptsTo (ptr + 0x2c#64) .full p1) ∗
      (ptsToU64 ptr .full msg.epoch ∗ R)) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun p0 => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun p1 => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hp0, hp1⟩ => ?_
    unfold ChunkOwn
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      (⌜(ptr + 0x0a#64).toNat + 0x22 ≤ 2 ^ 64⌝ ∗
        ptsTo (ptr + 0x0a#64) .full c.data.toList ∗
        ptsToU16 ((ptr + 0x0a#64) + 0x20#64) .full c.index) ∗
      (ptsToU64 ptr .full msg.epoch ∗
       ptsToU8 (ptr + 8#64) .full tag ∗
       ptsTo (ptr + 9#64) .full p0 ∗
       ptsTo (ptr + 0x2c#64) .full p1 ∗ R)) ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun _ => ?_
    refine reaches_forget_u64 ptr msg.epoch (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (ptr + 8#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (ptr + 9#64) 1 (by sep_frame; exact Entails.rfl) hp0 ?_
    refine reaches_forget_ptsTo (ptr + 0x0a#64) 32 (by sep_frame; exact Entails.rfl) c.data.toList_length ?_
    refine reaches_forget_ptsTo ((ptr + 0x0a#64) + 0x20#64) 2
      (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (ptr + 0x2c#64) 4 (by sep_frame; exact Entails.rfl) hp1 ?_
    refine reaches_merge_uninit ptr 8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ptr 9 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ptr 10 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ptr 42 2 (by decide)
      (by rw [show (ptr + 0x0a#64) + 0x20#64 = ptr + 42#64 by bv_omega]
          sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ptr 44 4 (by decide)
      (by rw [show ptr + 0x2c#64 = ptr + 44#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    exact hk
  have hpad : ∀ (tag : BitVec 8),
      Reaches onExit pc
        ((ptsToU64 ptr .full msg.epoch ∗
          (∃ₛ pad : List (BitVec 8),
            ⌜pad.length = 39⌝ ∗
            ptsToU8 (ptr + 8#64) .full tag ∗
            ptsTo (ptr + 9#64) .full pad)) ∗ R) post := by
    intro tag
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      (∃ₛ pad : List (BitVec 8),
        ⌜pad.length = 39⌝ ∗
        ptsToU8 (ptr + 8#64) .full tag ∗
        ptsTo (ptr + 9#64) .full pad) ∗
      (ptsToU64 ptr .full msg.epoch ∗ R)) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun h39 => ?_
    refine reaches_forget_u64 ptr msg.epoch (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (ptr + 8#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (ptr + 9#64) 39 (by sep_frame; exact Entails.rfl) h39 ?_
    refine reaches_merge_uninit ptr 8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ptr 9 39 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact hk
  cases msg.payload with
  | none => exact hpad 0#8
  | hdr c => exact hchunk 1#8 c
  | ek c => exact hchunk 2#8 c
  | ekCt1Ack c => exact hchunk 3#8 c
  | ct1Ack _ => exact hpad 4#8
  | ct1 c => exact hchunk 5#8 c
  | ct2 c => exact hchunk 6#8 c

theorem split_sret72_q0_u64 (sretPtr : BitVec 64) {bs : List (BitVec 8)}
    (_hbnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64) (hlen : bs.length = 0x48) :
    ptsTo sretPtr .full bs =
      (ptsTo sretPtr .full (bs.take 8) ∗
       ptsTo (sretPtr + 8#64) .full ((bs.drop 8).take 16) ∗
       ptsTo (sretPtr + 0x18#64) .full ((bs.drop 24).take 8) ∗
       ptsTo (sretPtr + 0x20#64) .full (bs.drop 32)) := by
  have hsplit32 : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 _).symm
  have hsplit24 : bs.take 32 = bs.take 24 ++ (bs.drop 24).take 8 := by
    rw [← List.take_append_drop 24 (bs.take 32), List.take_take, Nat.min_eq_left (by omega),
      List.drop_take]
  have hsplit8 : bs.take 24 = bs.take 8 ++ (bs.drop 8).take 16 := by
    rw [← List.take_append_drop 8 (bs.take 24), List.take_take, Nat.min_eq_left (by omega),
      List.drop_take]
  conv_lhs => rw [hsplit32, hsplit24, hsplit8]
  have a1 := ptsTo_append (addr := sretPtr) (dq := .full)
    (bs1 := (bs.take 8 ++ (bs.drop 8).take 16) ++ (bs.drop 24).take 8)
    (bs2 := bs.drop 32) (by simp [hlen])
  rw [show ((bs.take 8 ++ (bs.drop 8).take 16) ++ (bs.drop 24).take 8).length = 32
    by simp [hlen]] at a1
  have a2 := ptsTo_append (addr := sretPtr) (dq := .full)
    (bs1 := bs.take 8 ++ (bs.drop 8).take 16)
    (bs2 := (bs.drop 24).take 8) (by simp [hlen])
  rw [show (bs.take 8 ++ (bs.drop 8).take 16).length = 24 by simp [hlen]] at a2
  have a3 := ptsTo_append (addr := sretPtr) (dq := .full)
    (bs1 := bs.take 8) (bs2 := (bs.drop 8).take 16) (by simp [hlen])
  rw [show (bs.take 8).length = 8 by simp [hlen]] at a3
  rw [a1, a2, a3]
  apply Carbon.Entails.antisymm <;> sep_perm

theorem split_sret72_u8 (sretPtr : BitVec 64) {bs : List (BitVec 8)}
    (_hbnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64) (hlen : bs.length = 0x48) :
    ptsTo sretPtr .full bs =
      (ptsTo sretPtr .full (bs.take 8) ∗
       ptsTo (sretPtr + 8#64) .full ((bs.drop 8).take 1) ∗
       ptsTo (sretPtr + 9#64) .full ((bs.drop 9).take 23) ∗
       ptsTo (sretPtr + 0x20#64) .full (bs.drop 32)) := by
  have hsplit32 : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 _).symm
  have hsplit9 : bs.take 32 = bs.take 9 ++ (bs.drop 9).take 23 := by
    rw [← List.take_append_drop 9 (bs.take 32), List.take_take, Nat.min_eq_left (by omega),
      List.drop_take]
  have hsplit8 : bs.take 9 = bs.take 8 ++ (bs.drop 8).take 1 := by
    rw [← List.take_append_drop 8 (bs.take 9), List.take_take, Nat.min_eq_left (by omega),
      List.drop_take]
  conv_lhs => rw [hsplit32, hsplit9, hsplit8]
  have a1 := ptsTo_append (addr := sretPtr) (dq := .full)
    (bs1 := (bs.take 8 ++ (bs.drop 8).take 1) ++ (bs.drop 9).take 23)
    (bs2 := bs.drop 32) (by simp [hlen])
  rw [show ((bs.take 8 ++ (bs.drop 8).take 1) ++ (bs.drop 9).take 23).length = 32
    by simp [hlen]] at a1
  have a2 := ptsTo_append (addr := sretPtr) (dq := .full)
    (bs1 := bs.take 8 ++ (bs.drop 8).take 1)
    (bs2 := (bs.drop 9).take 23) (by simp [hlen])
  rw [show (bs.take 8 ++ (bs.drop 8).take 1).length = 9 by simp [hlen]] at a2
  have a3 := ptsTo_append (addr := sretPtr) (dq := .full)
    (bs1 := bs.take 8) (bs2 := (bs.drop 8).take 1) (by simp [hlen])
  rw [show (bs.take 8).length = 8 by simp [hlen]] at a3
  rw [a1, a2, a3]
  apply Carbon.Entails.antisymm <;> sep_perm

end LibsignalBinary.Proofs.Cli.SpqrSendChainLayout
