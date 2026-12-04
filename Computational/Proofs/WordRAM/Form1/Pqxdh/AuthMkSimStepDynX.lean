/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Native.PqLay
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps
import Computational.Proofs.WordRAM.Form1.SokS
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Per-step `exactX` bound for `canonAuMkR.handle` (`#18 PQ-AU-SIM-mk`) (`AuthMkSimStepDynX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

1. `mkStBShp : BShp MkStTy` (the dynX state shape) and `MkDynStInv Lq s`;
2. `BShpOK.mono` and the query shape `authQBShp` with `authQ_bshpOK` (every query byte field has
   length `≤ |encQ t| / 9`);
3. **`canonAuMk_handle_exactX_le`**: the cap-free per-step `exactX` bound, linear in
   `|encQ t|` and `Lq`, via `evalCompDX_sound` instantiated on the dispatched handle.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqPrfMkIface)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (MkStTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BLin.eval BShp BShpOK baseOK
  natOK)

/-! ## §1. State shape -/

/-- Uniform shape: every byte field bounded by `b`, every `nat` unconstrained. -/
@[expose] def bshpBot (b : BLin) : (t : Ty pqAtomicSig) → BShp t
  | .base _ => b
  | .nat => none
  | .prod t u | .sum t u => (bshpBot b t, bshpBot b u)
  | .opt t | .list t | .tbl t => bshpBot b t
  | .unit | .bool => ()

/-- The dynX state shape of `canonAuMkR` (mirrors the reach shape `mkStShp`). -/
@[expose] def mkStBShp : BShp MkStTy :=
  let c0 : BLin := ⟨0, 0⟩
  let c32 : BLin := ⟨32, 0⟩
  let c15k : BLin := ⟨14564, 0⟩
  let c30k : BLin := ⟨30000, 0⟩
  let g200k : BLin := ⟨200000, 1⟩
  let g1m : BLin := ⟨1000000, 2⟩
  let c932k : BLin := ⟨932068, 0⟩
  let dkShp : BLin × (BLin × BLin) := (c32, (c32, c32))
  let sessShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryTy) :=
    (bshpBot c0 _, (g200k, (g200k, (g200k, (g200k,
      ((), ((), ((), (c32, (c32, ((), ())))))))))))
  let initKemShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initKemRecordTy) :=
    (bshpBot c0 _, (g200k, (c30k, c30k)))
  let recvKemShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvKemRecordTy) :=
    (none, (none, (c30k, (c30k, (g200k, c30k)))))
  -- `sentOPKEvents` / `sentNoOPKEvents` entries, field-wise as built by `soMk` / `snoMk`
  -- (32-byte keys, 1568-byte `pk1` / `ct`, message, `matched`).
  let soShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentOPKEventTy) :=
    (c15k, (c15k, (g200k, (g200k, (c15k, (g200k, (c30k, (g200k, ()))))))))
  let snoShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentNoOPKEventTy) :=
    (c15k, (c15k, (g200k, (c15k, (g200k, (c30k, (g200k, ())))))))
  let authStShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) :=
    ((), ((), ((none, bshpBot c15k _),
      (bshpBot c30k _, (bshpBot c15k _,
        (sessShp, (bshpBot g1m _, (bshpBot g1m _,
          (bshpBot g1m _, (bshpBot g1m _, (soShp,
            (snoShp, (bshpBot g1m _, (bshpBot g1m _,
              ((g200k, dkShp),
                (((g200k, g200k), (c32, c32)), bshpBot g200k _))))))))))))))))
  let iasShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy) :=
    (bshpBot c0 _, (c15k, (g200k, (g200k, (g200k, (g200k, (g200k, (g200k, (g200k,
      (c932k, (g1m, (g1m, (g1m, (g1m, (dkShp,
        (c15k, (c15k, (c15k, (c15k, (c15k, (c15k, c15k)))))))))))))))))))))
  let mkCacheShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authMkSaltCacheTy) :=
    ((bshpBot c0 _, c932k), (none, (c15k, (c15k, c15k))))
  let fhstShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy) :=
    ((authStShp, (initKemShp, (recvKemShp, iasShp))),
     (none, (mkCacheShp, bshpBot c0 _)))
  let prfShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy) :=
    (none, ((), (none, ((), fhstShp))))
  let roAvlShp : BShp Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roAvlTy :=
    (none, (none, ((g200k, dkShp), (none, (none, none)))))
  let rootAvlShp :
      BShp Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roRootAvlTy :=
    (none, (none, (((g200k, g200k), (c32, c32)), (none, (none, none)))))
  let shShp : BShp Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.shA :=
    (iasShp, (c15k, (c15k, c15k)))
  ((prfShp, (roAvlShp, rootAvlShp)), shShp)

/-- **dynX state invariant** of `canonAuMkR` at wire-byte scale `Lq`. -/
@[expose] def MkDynStInv (Lq : ℕ) (s : MkStTy.denote) : Prop :=
  BShpOK Lq MkStTy mkStBShp s

/-! ## §2. Monotonicity -/

theorem BShpOK.mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    ∀ (t : Ty pqAtomicSig) (sh : BShp t) (v : t.denote), BShpOK L₁ t sh v → BShpOK L₂ t sh v
  | .base s, sh, v, hv => by
      have hb : sh.eval L₁ ≤ sh.eval L₂ := by
        simp only [BLin.eval]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
      cases s <;> first | exact le_trans hv hb | trivial
  | .nat, some b, n, hv => le_trans hv (by
      simp only [BLin.eval]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
  | .nat, none, _, _ => trivial
  | .unit, _, _, _ => trivial
  | .bool, _, _, _ => trivial
  | .opt t, s, x, hv => fun v hx => BShpOK.mono h t s v (hv v hx)
  | .prod t u, s, v, hv => ⟨BShpOK.mono h t s.1 v.1 hv.1, BShpOK.mono h u s.2 v.2 hv.2⟩
  | .sum t u, s, x, hv =>
      ⟨fun a ha => BShpOK.mono h t s.1 a (hv.1 a ha), fun b hb => BShpOK.mono h u s.2 b (hv.2 b hb)⟩
  | .list t, s, xs, hv => fun x hx => BShpOK.mono h t s x (hv x hx)
  | .tbl t, s, f, hv => fun i => BShpOK.mono h t s (f i) (hv i)

theorem MkDynStInv.mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) {s : MkStTy.denote} (hs : MkDynStInv L₁ s) :
    MkDynStInv L₂ s :=
  BShpOK.mono h MkStTy mkStBShp s hs

/-! ## §3. Query shape -/

/-- Query shape: every query byte field has length `≤ L`. -/
@[expose] def authQBShp (S : Setup) : BShp (authCodec S).Q := bshpBot ⟨0, 1⟩ _

theorem bshpOK_inl {L : ℕ} {t u : Ty pqAtomicSig} {s : BShp (.sum t u)} {a : t.denote}
    (h : BShpOK L t s.1 a) : BShpOK L (.sum t u) s (.inl a) :=
  ⟨fun _ ha => (by cases ha; exact h), fun _ hb => (by cases hb)⟩

theorem bshpOK_inr {L : ℕ} {t u : Ty pqAtomicSig} {s : BShp (.sum t u)} {b : u.denote}
    (h : BShpOK L u s.2 b) : BShpOK L (.sum t u) s (.inr b) :=
  ⟨fun _ ha => (by cases ha), fun _ hb => (by cases hb; exact h)⟩

/-- **Query shape soundness**: every byte field of `qenc t` has length `≤ |encQ t| / 9`. -/
theorem authQ_bshpOK (S : Setup) (t : AuthQuery S) :
    BShpOK (((authGame S).encQ t).length / 9) (authCodec S).Q (authQBShp S) ((authCodec S).qenc t) := by
  obtain ⟨n, hn⟩ : ∃ n, ((authGame S).encQ t).length = n := ⟨_, rfl⟩
  have henc : (BitCodec.encode t).length = n := hn
  rw [hn]
  cases t with
  | initPrin u =>
      repeat (first | apply bshpOK_inl | apply bshpOK_inr)
      trivial
  | corruptIK u =>
      repeat (first | apply bshpOK_inl | apply bshpOK_inr)
      trivial
  | genSPK u j =>
      repeat (first | apply bshpOK_inl | apply bshpOK_inr)
      exact ⟨trivial, trivial⟩
  | genOPK u j o =>
      repeat (first | apply bshpOK_inl | apply bshpOK_inr)
      exact ⟨trivial, trivial, trivial⟩
  | sendOPK u i bu m0 m1 =>
      have hq : BitCodec.encode (AuthQuery.sendOPK u i bu m0 m1) =
          BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
            BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1 := rfl
      have hbu : BitCodec.encode bu = BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++
          BitCodec.encode bu.spkB ++ BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++
          BitCodec.encode bu.pqspkId ++ BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig := rfl
      rw [hq, hbu] at henc; simp only [List.length_append] at henc
      have := bytes_encode_length bu.ikB; have := bytes_encode_length bu.spkB
      have := bytes_encode_length bu.spkSig; have := bytes_encode_length bu.pqspkB
      have := bytes_encode_length bu.pqspkSig; have := bytes_encode_length m0
      have := bytes_encode_length m1
      have hopk : match bu.opkB? with | none => True | some (_, ob) => ob.length ≤ n / 9 := by
        rcases hop : bu.opkB? with _ | ⟨oid, ob⟩; · trivial
        have ho : BitCodec.encode (some (oid, ob)) = true :: (BitCodec.encode oid ++ BitCodec.encode ob) := rfl
        rw [hop, ho] at henc; simp only [List.length_cons, List.length_append] at henc
        have := bytes_encode_length ob; omega
      repeat (first | apply bshpOK_inl | apply bshpOK_inr)
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, ReductionDsl.bundleV, authQBShp]
      rcases hop : bu.opkB? with _ | ⟨oid, ob⟩ <;> simp only [hop] at hopk <;>
        simp only [BShpOK, bshpBot, baseOK, natOK, BLin.eval, Nat.zero_add, Nat.one_mul,
          true_and, reduceCtorEq, false_implies, implies_true, Option.some.injEq,
          forall_eq'] <;>
        and_intros <;> omega
  | sendNoOPK u i bu m0 m1 =>
      have hq : BitCodec.encode (AuthQuery.sendNoOPK u i bu m0 m1) =
          BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
            BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1 := rfl
      have hbu : BitCodec.encode bu = BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++
          BitCodec.encode bu.spkB ++ BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++
          BitCodec.encode bu.pqspkId ++ BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig := rfl
      rw [hq, hbu] at henc; simp only [List.length_append] at henc
      have := bytes_encode_length bu.ikB; have := bytes_encode_length bu.spkB
      have := bytes_encode_length bu.spkSig; have := bytes_encode_length bu.pqspkB
      have := bytes_encode_length bu.pqspkSig; have := bytes_encode_length m0
      have := bytes_encode_length m1
      have hopk : match bu.opkB? with | none => True | some (_, ob) => ob.length ≤ n / 9 := by
        rcases hop : bu.opkB? with _ | ⟨oid, ob⟩; · trivial
        have ho : BitCodec.encode (some (oid, ob)) = true :: (BitCodec.encode oid ++ BitCodec.encode ob) := rfl
        rw [hop, ho] at henc; simp only [List.length_cons, List.length_append] at henc
        have := bytes_encode_length ob; omega
      repeat (first | apply bshpOK_inl | apply bshpOK_inr)
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, ReductionDsl.bundleV, authQBShp]
      rcases hop : bu.opkB? with _ | ⟨oid, ob⟩ <;> simp only [hop] at hopk <;>
        simp only [BShpOK, bshpBot, baseOK, natOK, BLin.eval, Nat.zero_add, Nat.one_mul,
          true_and, reduceCtorEq, false_implies, implies_true, Option.some.injEq,
          forall_eq'] <;>
        and_intros <;> omega
  | recvOPK u j o msg =>
      have hq : BitCodec.encode (AuthQuery.recvOPK u j o msg) =
          BitCodec.encode (6 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j ++
            BitCodec.encode o ++ (BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
              BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
              BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt ++
              BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
              BitCodec.encode msg.aeadCt) := rfl
      rw [hq] at henc; simp only [List.length_append] at henc
      have := bytes_encode_length msg.hdr.ikAPk; have := bytes_encode_length msg.hdr.ekAPk
      have := bytes_encode_length msg.hdr.kemCt; have := bytes_encode_length msg.ephAPk
      have := bytes_encode_length msg.pqRatchetMsg; have := bytes_encode_length msg.aeadCt
      repeat (first | apply bshpOK_inl | apply bshpOK_inr)
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, SignalPqxdh.Costed.preKeyMsgV,
        ReductionDsl.hdrV, authQBShp]
      simp only [BShpOK, bshpBot, baseOK, natOK, BLin.eval, Nat.zero_add, Nat.one_mul, true_and,
        implies_true]
      and_intros <;> omega
  | recvNoOPK u j l msg =>
      have hq : BitCodec.encode (AuthQuery.recvNoOPK u j l msg) =
          BitCodec.encode (7 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j ++
            BitCodec.encode l ++ (BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
              BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
              BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt ++
              BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
              BitCodec.encode msg.aeadCt) := rfl
      rw [hq] at henc; simp only [List.length_append] at henc
      have := bytes_encode_length msg.hdr.ikAPk; have := bytes_encode_length msg.hdr.ekAPk
      have := bytes_encode_length msg.hdr.kemCt; have := bytes_encode_length msg.ephAPk
      have := bytes_encode_length msg.pqRatchetMsg; have := bytes_encode_length msg.aeadCt
      repeat (first | apply bshpOK_inl | apply bshpOK_inr)
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, SignalPqxdh.Costed.preKeyMsgV,
        ReductionDsl.hdrV, authQBShp]
      simp only [BShpOK, bshpBot, baseOK, natOK, BLin.eval, Nat.zero_add, Nat.one_mul, true_and,
        implies_true]
      and_intros <;> omega
  | roQuery sec =>
      have hq : BitCodec.encode (AuthQuery.roQuery (S := S) sec) =
          BitCodec.encode (8 : ℕ) ++ BitCodec.encode sec := rfl
      rw [hq, List.length_append, bytes_encode_length] at henc
      repeat (first | apply bshpOK_inl | apply bshpOK_inr)
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, authQBShp]
      simp only [BShpOK, bshpBot, baseOK, BLin.eval, Nat.zero_add, Nat.one_mul]
      omega
  | roRootQuery rk dh =>
      have hq : BitCodec.encode (AuthQuery.roRootQuery (S := S) rk dh) =
          BitCodec.encode (9 : ℕ) ++ BitCodec.encode rk ++ BitCodec.encode dh := rfl
      rw [hq, List.length_append, List.length_append, bytes_encode_length, bytes_encode_length] at henc
      repeat (first | apply bshpOK_inl | apply bshpOK_inr)
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, authQBShp]
      simp only [BShpOK, bshpBot, baseOK, BLin.eval, Nat.zero_add, Nat.one_mul]
      omega
  | revealDhSecrets =>
      repeat (first | apply bshpOK_inl | apply bshpOK_inr)
      trivial
  | registerKey sk =>
      have hq : BitCodec.encode (AuthQuery.registerKey (S := S) sk) =
          BitCodec.encode (11 : ℕ) ++ BitCodec.encode sk := rfl
      rw [hq, List.length_append, bytes_encode_length] at henc
      repeat (first | apply bshpOK_inl | apply bshpOK_inr)
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, authQBShp]
      simp only [BShpOK, bshpBot, baseOK, BLin.eval, Nat.zero_add, Nat.one_mul]
      omega

/-! ## §4. Per-step `exactX` bound (cert-parameterized)

The `exactX` cost of `canonAuMkR.handle` is first transferred to the raw (pre-`reSampC`) `dynX` of
`canonPrfMkR.handle` (`canonAuMk_handle_exactX_le_rawDynX`); a soundness consequence of the tight
evaluator on that handle under the shape environment `mkStBShp ⊗ authQBShp S` then yields the
linear per-step bound once the environment is shown in-shape (`MkDynStInv Lq s` plus
`|encQ t| / 9 ≤ Lq`, via `authQ_bshpOK` and `BShpOK.mono`). -/

open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkR tightWidths)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfMsgKeys1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (auMkAns canonAuMkR_exactX_le_dynXT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (EnvBShp EnvBShpOK FuelPoly
  FuelPoly.eval auMkRawAns auMkRawTightSiteD dynX_reSampC_eq)

/-- The dynX shape environment of `canonAuMkR.handle`. -/
@[expose] def mkHandleEnvShp (S : Setup) : EnvBShp [MkStTy, (authCodec S).Q] :=
  .cons mkStBShp (.cons (authQBShp S) .nil)

/-- **`exactX` → raw `dynX`** on `canonAuMkR.handle` (tight table, `reSampC` transfer). -/
theorem canonAuMk_handle_exactX_le_rawDynX (S : Setup) (b : QueryBudget) {w : ℕ} (hw6 : 6 ≤ w)
    (ρ : Env [MkStTy, (authCodec S).Q]) :
    exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
        (canonAuMkR S b w (by omega)).handle ρ ≤
      dynX auMkRawAns (auMkRawTightSiteD w)
        (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle ρ :=
  ((canonAuMkR_exactX_le_dynXT S b hw6).2.1 ρ).trans (dynX_reSampC_eq (by omega) _ ρ).le

/-! ## §5. Dispatch descent: `canonPrfMkC` commutes with renaming

Copied verbatim from the `private` helpers of `AuthC3aRes` (lines 1956–2141 there), so the RO arms
of the dispatched handle can be peeled to their own 3-entry environments via `dynX_rename`. -/

section Rename

open _root_.ReductionDsl (Var)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename liftRen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonPrfMkC)
open _root_.SignalPqxdh.Costed (AuthPTag)

private theorem castPB_exprRename {a b : ℕ+} (h : a = b) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (CanonComp.PBT a)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.castPB h e) =
      CanonComp.castPB h (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  cases h; rfl

private theorem widenPBE_exprRename (k M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (CanonComp.PBT k)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenPBE k M e) =
      CanonComp.widenPBE k M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenPBE
  split_ifs with h hlt
  · exact castPB_exprRename h ξ e
  · exact castPB_exprRename (CanonComp.k_add_pnatSub hlt) ξ _
  · rfl

private theorem widenSigDom_exprRename (m M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (.prod (CanonComp.PBT m) (CanonComp.PBT 64)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenSigDom m M e) =
      CanonComp.widenSigDom m M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenSigDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename]; rfl

private theorem widenSpqrRecvDom_exprRename (c M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (CanonComp.PBT c))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenSpqrRecvDom c M e) =
      CanonComp.widenSpqrRecvDom c M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename]; rfl

private theorem widenDmkDom_exprRename (s M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (.opt (CanonComp.PBT s)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenDmkDom s M e) =
      CanonComp.widenDmkDom s M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenDmkDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename]; rfl

private theorem widenAeadDom_exprRename (a b A B : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁
      (.prod SignalPqxdh.Costed.msgKeysT (.prod (CanonComp.PBT a) (CanonComp.PBT b)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenAeadDom a b A B e) =
      CanonComp.widenAeadDom a b A B (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename, widenPBE_exprRename]; rfl

private theorem canonSaltE_exprRename (s M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (.opt (CanonComp.PBT s))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.canonSaltE s M e) =
      CanonComp.canonSaltE s M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  dsimp only [CanonComp.canonSaltE, Computational.Proofs.SignalPqxdh.AtomicLift.exprRename]
  rw [widenPBE_exprRename, widenPBE_exprRename]
  rfl

private theorem canonAuthPTagQuery_chal_compRename (C : SignalPqxdh.Costed.ChallengerOracle)
    (W : CanonWidths) {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (t0 : AuthPTag) (e : Expr pqAtomicOps Δ₁ t0.dom) :
    CanonComp.canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C) (Sum.inl t') e')
      t0 (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) =
    compRename ξ (CanonComp.canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C) (Sum.inl t') e')
      t0 e) := by
  rcases t0 with t1 | t1
  · cases t1 with
    | sigSign m =>
        exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
          (Sum.inl (.inl (.sigSign W.sig)))) (widenSigDom_exprRename m W.sig ξ e).symm
    | sigVerify m =>
        exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
          (Sum.inl (.inl (.sigVerify W.sig)))) (widenSigDom_exprRename m W.sig ξ e).symm
    | hkdfDerive96 m =>
        exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
          (Sum.inl (.inl (.hkdfDerive96 W.hkdf)))) (widenPBE_exprRename m W.hkdf ξ e).symm
    | _ => rfl
  · cases t1 with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | spqrInitSend p c =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · refine congrArg
            (Comp.bind (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
              (Sum.inl (.inr (.spqrInitSend W.spqrP W.spqrC))) _))
            (congrArg Comp.ret ?_)
          dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename, widenPBE_exprRename]; rfl
    | spqrInitRecv p c =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with hp
        · subst hp
          exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
            (Sum.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))))
            (widenSpqrRecvDom_exprRename c W.spqrRecvC ξ e).symm
        · refine congrArg₂ Comp.bind
            (congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
              (Sum.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))))
              (widenSpqrRecvDom_exprRename c W.spqrRecvC ξ e).symm)
            (congrArg Comp.ret ?_)
          dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename]; rfl
    | deriveMsgKeys s =>
        exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
          (Sum.inl (.inr (.deriveMsgKeys W.dmk)))) (widenDmkDom_exprRename s W.dmk ξ e).symm
    | aeadEnc a m c =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with hc
        · subst hc
          exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
            (Sum.inl (.inr (.aeadEnc W.encA W.encM W.encC))))
            (widenAeadDom_exprRename a m W.encA W.encM ξ e).symm
        · refine congrArg₂ Comp.bind
            (congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
              (Sum.inl (.inr (.aeadEnc W.encA W.encM W.encC))))
              (widenAeadDom_exprRename a m W.encA W.encM ξ e).symm)
            (congrArg Comp.ret ?_)
          rw [widenPBE_exprRename]; rfl
    | aeadDec a c m =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with hm
        · subst hm
          exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
            (Sum.inl (.inr (.aeadDec W.decA W.decC W.decM))))
            (widenAeadDom_exprRename a c W.decA W.decC ξ e).symm
        · refine congrArg₂ Comp.bind
            (congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
              (Sum.inl (.inr (.aeadDec W.decA W.decC W.decM))))
              (widenAeadDom_exprRename a c W.decA W.decC ξ e).symm)
            (congrArg Comp.ret ?_)
          dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename]; rfl

theorem canonPrfMkC_compRename {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqPrfMkIface Δ₁ τ) :
    canonPrfMkC tightWidths (compRename ξ c0) =
      compRename ξ (canonPrfMkC tightWidths c0) := by
  induction c0 generalizing Δ₂ with
  | ret _ | sample _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 _) (ih2 _)
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) (ih1 _) (ih2 _)
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) (ih1 _) (ih2 _)
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) (ih1 _) (ih2 _)
  | iter n _ _ ih => exact congrArg (Comp.iter n _) (ih _)
  | findM K _ _ ih => exact congrArg (Comp.findM K _) (ih _)
  | anyM K _ _ ih => exact congrArg (Comp.anyM K _) (ih _)
  | mapM K _ _ ih => exact congrArg (Comp.mapM K _) (ih _)
  | consumeFirstM K _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM K _ q _) (ih _)
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) (ih _)
  | query g e =>
      rcases g with t0 | s0
      · exact canonAuthPTagQuery_chal_compRename SignalPqxdh.Costed.msgKeyPrfOracle
          tightWidths ξ t0 e
      · exact congrArg (Comp.query (I := pqPrfMkIface) (Sum.inr tightWidths.prfMk))
          (canonSaltE_exprRename s0 tightWidths.prfMk ξ e).symm

end Rename

/-! ## §6. Dispatch descent onto the RO arms

On an RO query the dispatched (canonicalized) handle's raw `dynX` is *equal* to that of the
canonicalized RO arm on its own 3-entry environment (`.var` scrutinees cost `0`). -/

section Descent

open _root_.ReductionDsl (PB Var)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfMk compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (roFixedShadowArmC
  roRootFixedShadowArmC dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (mkRebuildE
  prfMkKindHandleC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC)
open Computational.Proofs.WordRAM.Form1.SokS (dynX_rename)

/-- The (un-renamed) `roQuery` arm of `prfMkKindHandleC S F`. -/
@[expose] def mkRoArmC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [PB 192, MkStTy, (authCodec S).Q] (.prod (authCodec S).R MkStTy) :=
  shadowArmC (.bind (roFixedShadowArmC aiPrfMk F.K_cap
      (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))

/-- The (un-renamed) `roRootQuery` arm of `prfMkKindHandleC S F`. -/
@[expose] def mkRoRootArmC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [.prod (PB 32) (PB 32), MkStTy, (authCodec S).Q]
      (.prod (authCodec S).R MkStTy) :=
  shadowArmC (.bind (roRootFixedShadowArmC aiPrfMk F.K_cap
      (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))

variable (A : AnsPred pqPrfMkIface) (W : SiteD pqAtomicOps pqPrfMkIface)

theorem dynX_canon_caseSum_v0_inr {Γ : List (Ty pqAtomicSig)} {a c t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqPrfMkIface (a :: .sum a c :: Γ) t)
    (r : Comp pqAtomicOps pqPrfMkIface (c :: .sum a c :: Γ) t) (x : c.denote) (ρ : Env Γ) :
    dynX A W (canonPrfMkC tightWidths (.caseSum .v0 l r)) (.cons (Sum.inr x) ρ) =
      dynX A W (canonPrfMkC tightWidths r) (.cons x (.cons (Sum.inr x) ρ)) := by
  exact Nat.zero_add _

theorem dynX_canon_caseSum_v0_inl {Γ : List (Ty pqAtomicSig)} {a c t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqPrfMkIface (a :: .sum a c :: Γ) t)
    (r : Comp pqAtomicOps pqPrfMkIface (c :: .sum a c :: Γ) t) (x : a.denote) (ρ : Env Γ) :
    dynX A W (canonPrfMkC tightWidths (.caseSum .v0 l r)) (.cons (Sum.inl x) ρ) =
      dynX A W (canonPrfMkC tightWidths l) (.cons x (.cons (Sum.inl x) ρ)) := by
  exact Nat.zero_add _

theorem dynX_canon_caseSum_v1_inr {Γ : List (Ty pqAtomicSig)} {a c d t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqPrfMkIface (a :: d :: .sum a c :: Γ) t)
    (r : Comp pqAtomicOps pqPrfMkIface (c :: d :: .sum a c :: Γ) t) (y : d.denote) (x : c.denote)
    (ρ : Env Γ) :
    dynX A W (canonPrfMkC tightWidths (.caseSum (.var (.succ .zero)) l r))
        (.cons y (.cons (Sum.inr x) ρ)) =
      dynX A W (canonPrfMkC tightWidths r) (.cons x (.cons y (.cons (Sum.inr x) ρ))) :=
  Nat.zero_add _

/-- **RO-query descent**: on `qenc t = inr⁸ (inl x)` the handle's `dynX` is the RO arm's. -/
theorem dynX_mkHandle_ro (S : Setup) (b : QueryBudget) (s : MkStTy.denote) (t : AuthQuery S)
    (x : (PB 192).denote)
    (hq : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) :
    dynX A W (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonPrfMkC tightWidths (mkRoArmC S (AuthKindFuels.ofBudget S b)))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  unfold prfMkKindHandleC dispatchAuthQ
  dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 7 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

/-- **RO-root-query descent**: on `qenc t = inr⁹ (inl x)` the handle's `dynX` is the root arm's. -/
theorem dynX_mkHandle_roRoot (S : Setup) (b : QueryBudget) (s : MkStTy.denote) (t : AuthQuery S)
    (x : (Ty.prod (PB 32) (PB 32)).denote)
    (hq : (authCodec S).qenc t =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) :
    dynX A W (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonPrfMkC tightWidths (mkRoRootArmC S (AuthKindFuels.ofBudget S b)))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  unfold prfMkKindHandleC dispatchAuthQ
  dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 8 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

/-- Arm environment shapes (payload, state, query). -/
@[expose] def mkRoEnvShp (S : Setup) : EnvBShp [PB 192, MkStTy, (authCodec S).Q] :=
  .cons (bshpBot ⟨0, 1⟩ _) (mkHandleEnvShp S)

@[expose] def mkRoRootEnvShp (S : Setup) :
    EnvBShp [.prod (PB 32) (PB 32), MkStTy, (authCodec S).Q] :=
  .cons (bshpBot ⟨0, 1⟩ _) (mkHandleEnvShp S)

end Descent

/-! ## §7. Kind `≠ 0` per-step bound from the two RO-arm soundness consequences -/

section KindRo

open _root_.ReductionDsl (PB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC)

/-- Kind `≠ 0` per-step bound for an arbitrary target `T` bounding both RO arms. -/
theorem canonAuMk_handle_exactX_le_roArmsT (S : Setup) (b : QueryBudget) {w : ℕ} (hw6 : 6 ≤ w)
    {Lq T : ℕ}
    (hRo : ∀ ρ, EnvBShpOK Lq (mkRoEnvShp S) ρ →
      dynX auMkRawAns (auMkRawTightSiteD w)
        (canonPrfMkC tightWidths (mkRoArmC S (AuthKindFuels.ofBudget S b))) ρ ≤ T)
    (hRoot : ∀ ρ, EnvBShpOK Lq (mkRoRootEnvShp S) ρ →
      dynX auMkRawAns (auMkRawTightSiteD w)
        (canonPrfMkC tightWidths (mkRoRootArmC S (AuthKindFuels.ofBudget S b))) ρ ≤ T)
    {s : MkStTy.denote} (t : AuthQuery S) (hk : (authGame S).kind t ≠ 0) (hs : MkDynStInv Lq s)
    (hq : ((authGame S).encQ t).length / 9 ≤ Lq) :
    exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
        (canonAuMkR S b w (by omega)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      T := by
  have hQ := BShpOK.mono hq _ _ _ (authQ_bshpOK S t)
  have hraw : dynX auMkRawAns (auMkRawTightSiteD w)
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ T := by
    cases t with
    | roQuery sec =>
        rw [dynX_mkHandle_ro _ _ S b s _ _ rfl]
        exact hRo _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl
          |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩
    | roRootQuery rk dh =>
        rw [dynX_mkHandle_roRoot _ _ S b s _ _ rfl]
        exact hRoot _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl
          |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩
    | _ => exact (hk rfl).elim
  exact (canonAuMk_handle_exactX_le_rawDynX S b hw6 _).trans hraw

/-- Coefficient side conditions of an RO-arm fuel polynomial (decidable; discharged by `decide`
on the concrete certificate output). -/
@[expose] def RoCoeffOK (bHL : ℕ) (p : FuelPoly) : Prop :=
  p.kOn = 0 ∧ p.kOn2 = 0 ∧ p.kDh = 0 ∧ p.kDh2 = 0 ∧ p.kRo = 0 ∧ p.c ≤ 150000000 ∧
    p.kH ≤ 10000 ∧ p.kL ≤ 800 ∧ p.kHL ≤ bHL ∧ p.kOnL = 0 ∧ p.kDhL = 0

instance (bHL : ℕ) (p : FuelPoly) : Decidable (RoCoeffOK bHL p) := by
  unfold RoCoeffOK; infer_instance

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (OpHook CompHooks evalCompDXG
  compLoopCaps LoopCapTag DXRes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK OpHookOK CompHooksOK
  evalCompDXG_sound)

/-- One evaluator certificate (with `Ks = []`) bounds `dynX` on every shape-conforming env. -/
theorem dynX_le_of_cert {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    (F : AuthKindFuels) (M L : ℕ) {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred I}
    {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD pqAtomicOps I} {H : OpHook}
    (hH : OpHookOK F M L W.f H) {CH : CompHooks I} (hCH : CompHooksOK F M L A W CH)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) (r : DXRes t)
    (hc : evalCompDXG H CH cs sh c = some r) (hk : CapsOK F M (compLoopCaps c ++ []) cs) :
    ∀ ρ, EnvBShpOK L sh ρ → dynX A W c ρ ≤ r.1.eval F M L :=
  fun ρ hρ => ((evalCompDXG_sound F M L A W H hH CH hCH c cs sh r hc [] hk).2 ρ hρ).1

end KindRo

/-! ## §7b. Concrete RO-arm certificates (`S`-free generic arms, closed by `rfl`) -/

section KindRoCert

open _root_.ReductionDsl (PB)
open _root_.SignalPqxdh.Costed (authQT authRT)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (roFixedShadowArmC
  roRootFixedShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (mkRebuildE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (OpHook CompHooks evalCompDXG
  compLoopCaps LoopCapTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK OpHookOK CompHooksOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps (compLoopCaps_canonPrfMkC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkOpH_ok auMkRawCH
  auMkRawCH_ok)

/-- `mkRoArmC` with the `S`-independent codec types and only the AVL cap as parameter. -/
@[expose] def mkRoArmG (K : ℕ) :
    Comp pqAtomicOps pqPrfMkIface [PB 192, MkStTy, authQT] (.prod authRT MkStTy) :=
  shadowArmC (.bind (roFixedShadowArmC aiPrfMk K
      (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))

/-- `mkRoRootArmC` with the `S`-independent codec types and only the AVL cap as parameter. -/
@[expose] def mkRoRootArmG (K : ℕ) :
    Comp pqAtomicOps pqPrfMkIface [.prod (PB 32) (PB 32), MkStTy, authQT] (.prod authRT MkStTy) :=
  shadowArmC (.bind (roRootFixedShadowArmC aiPrfMk K
      (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))

@[expose] def mkRoEnvShpG : EnvBShp [PB 192, MkStTy, authQT] :=
  .cons (bshpBot ⟨0, 1⟩ _) (.cons mkStBShp (.cons (bshpBot ⟨0, 1⟩ _) .nil))

@[expose] def mkRoRootEnvShpG : EnvBShp [.prod (PB 32) (PB 32), MkStTy, authQT] :=
  .cons (bshpBot ⟨0, 1⟩ _) (.cons mkStBShp (.cons (bshpBot ⟨0, 1⟩ _) .nil))

/-- Certified fuel polynomial of the `roQuery` arm. -/
@[expose] def mkRoArmPoly : FuelPoly := ⟨4610, 0, 0, 0, 0, 0, 86, 3, 63, 0, 0⟩

/-- Certified fuel polynomial of the `roRootQuery` arm. -/
@[expose] def mkRoRootArmPoly : FuelPoly := ⟨3452, 0, 0, 0, 0, 0, 450, 6, 129, 0, 0⟩

theorem mkRoArmG_cert (K : ℕ) :
    (evalCompDXG auMkOpH auMkRawCH [.hCap, .hCap] mkRoEnvShpG
      (canonPrfMkC tightWidths (mkRoArmG K))).map (·.1) = some mkRoArmPoly := by
  kernel_rfl

theorem mkRoRootArmG_cert (K : ℕ) :
    (evalCompDXG auMkOpH auMkRawCH [.hCap, .hCap] mkRoRootEnvShpG
      (canonPrfMkC tightWidths (mkRoRootArmG K))).map (·.1) = some mkRoRootArmPoly := by
  kernel_rfl

theorem mkRoArmG_caps (K : ℕ) :
    compLoopCaps (canonPrfMkC tightWidths (mkRoArmG K)) = [avlHeightCap K, avlHeightCap K] := by
  rw [compLoopCaps_canonPrfMkC]
  rfl

theorem mkRoRootArmG_caps (K : ℕ) :
    compLoopCaps (canonPrfMkC tightWidths (mkRoRootArmG K)) =
      [avlHeightCap K, avlHeightCap K] := by
  rw [compLoopCaps_canonPrfMkC]
  rfl

/-- `dynX_le_of_cert` from a certificate on the fuel component only. -/
theorem dynX_le_of_certPoly {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    (F : AuthKindFuels) (M L : ℕ) {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred I}
    {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD pqAtomicOps I} {H : OpHook}
    (hH : OpHookOK F M L W.f H) {CH : CompHooks I} (hCH : CompHooksOK F M L A W CH)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) (p : FuelPoly)
    (hc : (evalCompDXG H CH cs sh c).map (·.1) = some p)
    (hk : CapsOK F M (compLoopCaps c ++ []) cs) :
    ∀ ρ, EnvBShpOK L sh ρ → dynX A W c ρ ≤ p.eval F M L := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact dynX_le_of_cert F M L hH hCH c cs sh r hr hk

/-- **Kind `≠ 0` per-step bound, cap-free**: `exactX` of `canonAuMkR.handle` on an RO query is
bounded by the sum of the two certified RO-arm fuel polynomials (linear in `Lq`, no `encQ`
length cap). -/
theorem canonAuMk_handle_exactX_le_kindRo (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (hw2 : w ≤ 192) {Lq : ℕ} {s : MkStTy.denote} (t : AuthQuery S)
    (hk : (authGame S).kind t ≠ 0) (hs : MkDynStInv Lq s)
    (hq : ((authGame S).encQ t).length / 9 ≤ Lq) :
    exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
        (canonAuMkR S b w (by omega)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      mkRoArmPoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq +
        mkRoRootArmPoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq := by
  have hcap : ∀ K : ℕ, CapsOK (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh
      ([avlHeightCap (AuthKindFuels.ofBudget S b).K_cap,
        avlHeightCap (AuthKindFuels.ofBudget S b).K_cap] ++ [])
      [LoopCapTag.hCap, LoopCapTag.hCap] := fun _ => ⟨le_refl _, le_refl _, trivial⟩
  have hRo := dynX_le_of_certPoly (A := auMkRawAns) (AuthKindFuels.ofBudget S b)
    (AuthKindFuels.ofBudget S b).M_dh Lq (auMkOpH_ok _ _ _ hw) (auMkRawCH_ok _ _ _ (by omega) hw2)
    _ _ _ _ (mkRoArmG_cert (AuthKindFuels.ofBudget S b).K_cap)
    (by rw [mkRoArmG_caps]; exact hcap 0)
  have hRoot := dynX_le_of_certPoly (A := auMkRawAns) (AuthKindFuels.ofBudget S b)
    (AuthKindFuels.ofBudget S b).M_dh Lq (auMkOpH_ok _ _ _ hw) (auMkRawCH_ok _ _ _ (by omega) hw2)
    _ _ _ _ (mkRoRootArmG_cert (AuthKindFuels.ofBudget S b).K_cap)
    (by rw [mkRoRootArmG_caps]; exact hcap 0)
  exact canonAuMk_handle_exactX_le_roArmsT S b (by omega)
    (fun ρ hρ => (hRo ρ hρ).trans (Nat.le_add_right _ _))
    (fun ρ hρ => (hRoot ρ hρ).trans (Nat.le_add_left _ _)) t hk hs hq

end KindRoCert

section KindOnArith

/-- Coefficient side conditions of a kind-0 fuel polynomial against `a · cOn` (decidable). -/
@[expose] def OnCoeffOK (a C BL bHL : ℕ) (p : FuelPoly) : Prop :=
  p.kOn2 = 0 ∧ p.kDh2 = 0 ∧ p.kOn ≤ 20300 * a ∧ p.kDh ≤ 73500 * a ∧ p.kRo ≤ 797 * a ∧
    p.kH ≤ 4250 * a ∧ p.c ≤ C ∧ p.kL ≤ BL ∧ p.kHL ≤ bHL ∧ p.kOnL = 0 ∧ p.kDhL = 0

instance (a C BL bHL : ℕ) (p : FuelPoly) : Decidable (OnCoeffOK a C BL bHL p) := by
  unfold OnCoeffOK; infer_instance

end KindOnArith

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX
