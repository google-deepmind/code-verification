/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`TrackFuel` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue
-- proof-setup: allow-public-import (`SpqrQryOK`, `KEOK.spqrTabledD` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlBraidKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj
-- proof-setup: allow-public-import (`isStruct` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Tracker-lookup glue fuel of the halted DR step (`HaltedKindH7AsmTrack`, #67 H7 assembly)

Untrusted, proofs only. `trackFuel`: `TrackFuel … (2 * BqNeg + trackK)` from the
`spqrNegotiateInit` query premise at width `6100000` (the `SpqrRecvQry.1` width).

* `negInit_toQ_len`: the `.spqrNegotiateInit` query wire length is `≤ 62 + bLen x.2.2`;
* `braidArg_keok` / `braid_keok`: one initial V1 braid state (`initV1BraidStE`, one tabled
  `spqrNegotiateInit` on the 32-byte key, bound `trkArgC + BqNeg + trkLitC`);
* `initTrackZero_keok`: the fresh tracker `initTrackZeroE` (two braids);
* `getOpt_keok`: the op-free `listGetOptE` lookup (zero work; the fold-counter fits come from
  `KindReach`'s session-list length and the clamped `idx ≤ 2^(w-2)`);
* `trackFuel`: the `caseOpt` assembly.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open _root_.ReductionDsl (Env Expr Ty Var atomicSig atomicE2EOps AtomicSpqrKemOp AtomicPureOp)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sessDomTy sessDom_noTbl sessOpTagBits)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpSer e2eOpSer_bits
  sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KindReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct KEOK.mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj (KEOK.snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlBraidKEOK (KEOK.spqrTabledD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK bLen spqrAOp
  spqrAOp_tabled spqrKTag)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed initV1BraidStE
  initKemFailTrackE initKemFailSessionTrackE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stepCtx trkCtx trackE
  stOps nInstOf topE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue (TrkPre GlueHyps TrackFuel
  StepPre Pre2 Pre3)
open CryptoVerification.E2E.RAM (BhG)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (isStruct
  isStruct_noOps isStruct_fits)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListGetOptE)

/-! ## Budget constants -/

/-- Static work of one braid argument `(u8 1, (u32 dir, bv256ToBytes32 key))`. -/
@[expose] def trkArgC : ℕ := 2 ^ 20

/-- Static work of one `bytesLit 32 []` fallback. -/
@[expose] def trkLitC : ℕ := 2 ^ 16

/-- Total budget of `trackE` beyond the two `spqrNegotiateInit` queries. -/
@[expose] def trackK : ℕ := 2 ^ 23

/-! ## Query length -/

/-- `.spqrNegotiateInit` query wire length bound (prefix `[false, true]`, tag `≤ 20`, `u8` `8`,
`u32` `32`). -/
theorem negInit_toQ_len (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrNegotiateInit)).denote) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrNegotiateInit) x)).length
      ≤ 62 + bLen ℓ Pt x.2.2 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .spqrNegotiateInit)
    (spqrAOp_tabled S ℓ Pt MP .spqrNegotiateInit) rfl x)
  have hb' : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrNegotiateInit) x)).length =
      ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w
        (spqrAOp ℓ MP .spqrNegotiateInit) (spqrAOp_tabled S ℓ Pt MP .spqrNegotiateInit) rfl).2.bits
        x).length := hb.symm
  rw [hb']
  have htag := sessOpTagBits_len_le (.spqr .spqrNegotiateInit) rfl
  have hdom : (((sessDomTy ℓ Pt (.spqr .spqrNegotiateInit)).bitCodec
      (sessDom_noTbl (.spqr .spqrNegotiateInit))).encode x).length =
      (BitCodec.encode x.1).length + ((BitCodec.encode x.2.1).length + bLen ℓ Pt x.2.2) := by
    change (BitCodec.encode x.1 ++
      (BitCodec.encode x.2.1 ++ aEnc ℓ Pt (.bytes 32) x.2.2)).length = _
    simp only [bLen, List.length_append]
  have h8 := encode_bv_length x.1
  have h32 := encode_bv_length x.2.1
  change ([false, true] ++ sessOpTagBits (.spqr .spqrNegotiateInit) ++
    ((sessDomTy ℓ Pt (.spqr .spqrNegotiateInit)).bitCodec
      (sessDom_noTbl (.spqr .spqrNegotiateInit))).encode x).length ≤ _
  simp only [List.length_append, List.length_cons, List.length_nil, hdom]
  omega

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
private theorem fits_of_lt64 (hWin : RAMWordWindow w) (n : ℕ) (hn : n < 2 ^ 64) : Fits w n :=
  Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hWin.1)

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
private theorem fitsIo (hWin : RAMWordWindow w) (X : ℕ) (hX : X ≤ 2 ^ 40) :
    Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * (X + 1)) := by
  refine fits_of_lt64 hWin _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ hWin.2) (Nat.succ_le_succ hX)) ?_)
  norm_num [Computational.Proofs.WordRAM.Compile.Interface.opFitsK]

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
/-- One `bytesLit 32 []` fallback. -/
theorem lit_keok {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P ((EMB).pureE (.bytesLit 32 []) .unit : AE Γ _)
      (fun _ _ => True) trkLitC := by
  have hpure : ExprOps IsPureE2EOp ((EMB).pureE (.bytesLit 32 []) .unit : AE Γ _) := by
    simp [ExprOps, IsPureE2EOp]
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun _ _ _ => trivial) (fun ρ _ _ => ?_)
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
    simp only [exprFitsW]
    refine ⟨trivial, fits_of_lt64 hWin _ ?_, fitsIo hWin _ ?_⟩
    · change (aEnc ℓ Pt (.bytes 32) []).length < 2 ^ 64
      rw [Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length]; norm_num
    · change (ReductionDsl.atomicPureOps ℓ Pt).ioW (.bytesLit 32 []) _ ≤ 2 ^ 40
      simp [ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io,
        AtomicPureOp.eval]
  · dsimp only [pureifyExpr, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl,
      exprWork]
    have hr : ∀ x, rkPureOpW ℓ Pt w (.bytesLit 32 []) x = 54400 := fun _ => by
      simp [rkPureOpW, Computational.Proofs.WordRAM.Compile.CompMFTable.compSz,
        AtomicPureOp.cost, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io,
        AtomicPureOp.eval]
    rw [hr]; unfold trkLitC; norm_num

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
/-- The `u64Lit 1` tracker epoch. -/
theorem u64_keok {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P ((EMB).pureE (.u64Lit 1#64) .unit : AE Γ _)
      (fun _ _ => True) trkLitC := by
  have hpure : ExprOps IsPureE2EOp ((EMB).pureE (.u64Lit 1#64) .unit : AE Γ _) := by
    simp [ExprOps, IsPureE2EOp]
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun _ _ _ => trivial) (fun ρ _ _ => ?_)
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
    simp only [exprFitsW]
    refine ⟨trivial, fits_of_lt64 hWin _ ?_, fitsIo hWin _ ?_⟩
    · change (BitCodec.encode (1#64 : BitVec 64)).length < 2 ^ 64
      rw [Computational.Proofs.MainSecurity.BitCodecProofs.encode_bitVec_length]; norm_num
    · change (ReductionDsl.atomicPureOps ℓ Pt).ioW (.u64Lit 1#64) _ ≤ 2 ^ 40
      simp [ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
  · dsimp only [pureifyExpr, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl,
      exprWork]
    have hr : ∀ x, rkPureOpW ℓ Pt w (.u64Lit 1#64) x = 6400 := fun _ => by
      simp [rkPureOpW, Computational.Proofs.WordRAM.Compile.CompMFTable.compSz,
        AtomicPureOp.cost, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    rw [hr]; unfold trkLitC; norm_num

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
/-- The zero key `bv256Lit 0`. -/
theorem key_keok {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P ((EMB).pureE (.bv256Lit 0#256) .unit : AE Γ _)
      (fun _ _ => True) trkLitC := by
  have hpure : ExprOps IsPureE2EOp ((EMB).pureE (.bv256Lit 0#256) .unit : AE Γ _) := by
    simp [ExprOps, IsPureE2EOp]
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun _ _ _ => trivial) (fun ρ _ _ => ?_)
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
    simp only [exprFitsW]
    refine ⟨trivial, fits_of_lt64 hWin _ ?_, fitsIo hWin _ ?_⟩
    · change (BitCodec.encode (0#256 : BitVec 256)).length < 2 ^ 64
      rw [Computational.Proofs.MainSecurity.BitCodecProofs.encode_bitVec_length]; norm_num
    · change (ReductionDsl.atomicPureOps ℓ Pt).ioW (.bv256Lit 0#256) _ ≤ 2 ^ 40
      simp [ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
  · dsimp only [pureifyExpr, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl,
      exprWork]
    have hr : ∀ x, rkPureOpW ℓ Pt w (.bv256Lit 0#256) x = 6400 := fun _ => by
      simp [rkPureOpW, Computational.Proofs.WordRAM.Compile.CompMFTable.compSz,
        AtomicPureOp.cost, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    rw [hr]; unfold trkLitC; norm_num

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
/-- Generic op-free leaf (zero work). -/
theorem noop_keok {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : AE Γ t) (h0 : ExprOps (fun _ => False) e) {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → exprFitsW w (aEnc ℓ Pt) e ρ) (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  have hpure : ExprOps IsPureE2EOp e :=
    Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono (fun _ hf => hf.elim) e h0
  refine KEOK.pure e hpure (fun ρ hp _ => ?_) (fun ρ hp _ => hq ρ hp) (fun ρ _ _ => ?_)
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
    exact hfits ρ hp
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprWork_eq_zero_of_noOps
      _ _ ρ (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprOps_noOps_pureifyExpr
        _ hpure h0)]
    exact Nat.zero_le B

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
private theorem keok_true {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : AE Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun _ _ => True) B' :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.KindOK.conseq h
    (fun _ h => h) (fun _ _ _ _ => trivial) hB

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
private theorem length_keyToBytes32' (k : BitVec 256) : (CryptoGames.HMAC.keyToBytes32 k).length = 32 := by
  simp [CryptoGames.HMAC.keyToBytes32]

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
/-- One braid argument `(u8 1, (u32 dir, bv256ToBytes32 key))`. -/
theorem braidArg_keok (d : BitVec 32) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (.pair ((EMB).pureE (.u8Lit 1#8) .unit) (.pair ((EMB).pureE (.u32Lit d) .unit)
        ((EMB).pureE .bv256ToBytes32 .v0)) :
        AE (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) (AtomicSpqrKemOp.dom ℓ Pt .spqrNegotiateInit))
      (fun _ x => bLen ℓ Pt x.2.2 ≤ 289) trkArgC := by
  have hpure : ExprOps IsPureE2EOp
      (.pair ((EMB).pureE (.u8Lit 1#8) .unit) (.pair ((EMB).pureE (.u32Lit d) .unit)
        ((EMB).pureE .bv256ToBytes32 .v0)) :
        AE (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) (AtomicSpqrKemOp.dom ℓ Pt .spqrNegotiateInit)) := by
    simp [ExprOps, IsPureE2EOp, Expr.v0]
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun ρ _ _ => ?_) (fun ρ _ _ => ?_)
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
    simp only [exprFitsW, Expr.eval, Expr.v0, true_and]
    refine ⟨⟨fits_of_lt64 hWin _ ?_, fitsIo hWin _ ?_⟩, ⟨fits_of_lt64 hWin _ ?_, fitsIo hWin _ ?_⟩,
      fits_of_lt64 hWin _ ?_, fitsIo hWin _ ?_⟩
    · change (BitCodec.encode (1#8 : BitVec 8)).length < 2 ^ 64
      rw [Computational.Proofs.MainSecurity.BitCodecProofs.encode_bitVec_length]; norm_num
    · change (ReductionDsl.atomicPureOps ℓ Pt).ioW (.u8Lit 1#8) () ≤ 2 ^ 40
      simp [ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    · change (BitCodec.encode d).length < 2 ^ 64
      rw [Computational.Proofs.MainSecurity.BitCodecProofs.encode_bitVec_length]; norm_num
    · change (ReductionDsl.atomicPureOps ℓ Pt).ioW (.u32Lit d) () ≤ 2 ^ 40
      simp [ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    · change (aEnc ℓ Pt (.bytes 32) (CryptoGames.HMAC.keyToBytes32 (ρ.get .zero))).length < 2 ^ 64
      rw [Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length,
        length_keyToBytes32']; norm_num
    · change (ReductionDsl.atomicPureOps ℓ Pt).ioW .bv256ToBytes32 (ρ.get .zero) ≤ 2 ^ 40
      simp [ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io,
        AtomicPureOp.eval]
  · show (aEnc ℓ Pt (.bytes 32) (CryptoGames.HMAC.keyToBytes32 (ρ.get .zero))).length ≤ 289
    rw [Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length, length_keyToBytes32']
  · dsimp only [pureifyExpr, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl,
      exprWork, Expr.v0]
    have h8 : ∀ x, rkPureOpW ℓ Pt w (.u8Lit 1#8) x = 4800 := fun _ => by
      simp [rkPureOpW, Computational.Proofs.WordRAM.Compile.CompMFTable.compSz,
        AtomicPureOp.cost, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    have h32 : ∀ x, rkPureOpW ℓ Pt w (.u32Lit d) x = 4800 := fun _ => by
      simp [rkPureOpW, Computational.Proofs.WordRAM.Compile.CompMFTable.compSz,
        AtomicPureOp.cost, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    have hk : ∀ x, rkPureOpW ℓ Pt w .bv256ToBytes32 x = 56000 := fun _ => by
      simp [rkPureOpW, Computational.Proofs.WordRAM.Compile.CompMFTable.compSz,
        AtomicPureOp.cost, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io,
        AtomicPureOp.eval]
    simp only [h8, h32, hk]
    unfold trkArgC; norm_num

omit [DecidableEq Pt] [Inhabited Pt] in
/-- One initial V1 braid state (`initV1BraidStE`): one tabled `spqrNegotiateInit`. -/
theorem braid_keok [Inhabited Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {N BqNeg : ℕ}
    (hNeg : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrNegotiateInit N BqNeg) (hN : 351 ≤ N)
    (isAlice : Bool) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (initV1BraidStE EMB isAlice .v0 : AE (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) _)
      (fun _ _ => True) (trkArgC + BqNeg + trkLitC) := by
  unfold initV1BraidStE
  refine KEOK.caseOpt (Q := fun _ _ => True) (Bbody := trkLitC)
    (KEOK.snd (KEOK.spqrTabledD hWin hℓ hcap .spqrNegotiateInit hNeg _
      (braidArg_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc) (Q_dom := Q_dom)
        (if isAlice then 0#32 else 1#32))
      (fun ρ x _ hx => le_trans (negInit_toQ_len S ℓ w Pt MP hWin x) (by omega))
      (Q := fun _ _ => True) (fun _ _ _ _ _ _ => trivial)))
    lit_keok ?_
  refine KEOK.mono (KEOK.caseOpt (Qe := fun _ _ => True) (Be := 0) (Bbody := trkLitC)
    (KEOK.struct (Q := fun _ _ => True) _ rfl (fun _ _ => trivial))
    lit_keok (KEOK.struct (Q := fun _ _ => True) _ rfl (fun _ _ => trivial))) (by omega)

omit [DecidableEq Pt] [Inhabited Pt] in
/-- The fresh tracker `initTrackZeroE` (two braids). -/
theorem initTrackZero_keok [Inhabited Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {N BqNeg : ℕ}
    (hNeg : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrNegotiateInit N BqNeg) (hN : 351 ≤ N)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (initKemFailSessionTrackE EMB ((EMB).pureE (.bv256Lit 0#256) .unit) : AE Γ _)
      (fun _ _ => True) (2 * BqNeg + trackK) := by
  unfold initKemFailSessionTrackE initKemFailTrackE
  refine keok_true (KEOK.pair (KEOK.letE (Qb := fun _ _ => True) key_keok (keok_true (KEOK.pair u64_keok
    (KEOK.pair (KEOK.struct (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial))
      (KEOK.pair (KEOK.pair (braid_keok hℓ hcap hNeg hN true) (braid_keok hℓ hcap hNeg hN false))
        (noop_keok (Q := fun _ _ => True) (B := 0) _ ?h0a ?fa (fun _ _ => trivial))))) le_rfl))
    (noop_keok (Q := fun _ _ => True) (B := 0) _ ?h0b ?fb (fun _ _ => trivial))) ?hB
  case h0a => simp [ExprOps]
  case h0b => simp [ExprOps]
  case fa =>
    intro ρ _
    simp [exprFitsW]
    exact fits_of_lt64 hWin 0 (by norm_num)
  case fb =>
    intro ρ _
    simp [exprFitsW]
  case hB =>
    have e1 : trkArgC = 1048576 := by norm_num [trkArgC]
    have e2 : trkLitC = 65536 := by norm_num [trkLitC]
    have e3 : trackK = 8388608 := by norm_num [trackK]
    rw [e1, e2, e3]
    clear hNeg hℓ hcap hN e1 e2 e3
    omega

private theorem foldr_cnt_fst {α β : Type} (g : α → ℕ × β → β) (z : β) :
    ∀ l : List α, (l.foldr (fun y acc => (acc.1 + 1, g y acc)) (0, z)).1 = l.length
  | [] => rfl
  | _ :: l => by simp only [List.foldr_cons, foldr_cnt_fst g z l, List.length_cons]

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
/-- The op-free `atomicListGetOptE` lookup (zero work). -/
theorem getOpt_keok {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (K : ℕ) (lE : AE Γ (.list t)) (iE : AE Γ .nat) (hl : isStruct lE = true)
    (hi : isStruct iE = true) (hF : ∀ ρ, P ρ → Fits w (K + 1 + iE.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicListGetOptE K lE iE) (fun _ _ => True) 0 := by
  refine noop_keok _ ?_ (fun ρ hp => ?_) (fun _ _ => trivial)
  · simp only [atomicListGetOptE, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_true]
    exact ⟨isStruct_noOps lE hl, isStruct_noOps iE hi⟩
  · have hFle : ∀ m, m ≤ K + 1 + iE.eval ρ → Fits w m := fun m hm => by
      have := hF ρ hp; unfold Fits at this ⊢; omega
    simp only [atomicListGetOptE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get,
      isStruct_fits w _ lE ρ hl, isStruct_fits w _ iE ρ hi, true_and, and_true]
    refine ⟨hFle K (by omega), hFle 0 (by omega), fun j x _ => ?_⟩
    rw [foldr_cnt_fst]
    have hc : (List.drop (j + 1) (List.take K (lE.eval ρ))).length ≤ K := by
      simp only [List.length_drop]; have := List.length_take_le K (lE.eval ρ); omega
    refine ⟨⟨hFle 1 (by omega), hFle _ (by omega)⟩, ⟨⟨hFle 1 (by omega), hFle _ (by omega)⟩,
      hFle _ (by omega)⟩, ?_⟩
    split <;> trivial

end Leaves

/-- `qenc t = .inr p` clamps the session index: `p.1 ≤ 2^(w-2)`. -/
theorem qenc_idx_le {S : Setup} {ℓ w : ℕ} {Pt : Type} {t : (BhG S ℓ).Domain} {p}
    (h : (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr p) : p.1 ≤ 2 ^ (w - 2) := by
  rcases t with a | ⟨i, sq⟩
  · rcases a with kq | ⟨sid⟩ <;> cases h
  · rw [← Sum.inr.inj h]; exact Nat.min_le_right _ _

section Main

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop)
  (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **(A4)** `TrackFuel` at `2 * BqNeg + trackK`, from the `spqrNegotiateInit` query premise. -/
theorem trackFuel (BqNeg : ℕ)
    (hNeg : SpqrQryOK S ℓ w Pt (mpArgsOfBundle MP) hWin qc Q_dom .spqrNegotiateInit 6100000 BqNeg) :
    TrackFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G (2 * BqNeg + trackK) := by
  intro hG m Γ'
  obtain ⟨_, hℓ, hFq, _⟩ := hG
  refine KEOK.mono (KEOK.caseOpt (Q := fun _ _ => True) (Bbody := 2 * BqNeg + trackK)
    (getOpt_keok (nInstOf S (onlineClampedBudget b) qStart) _ _ rfl rfl (fun ρ hp => ?_))
    (keok_true (initTrackZero_keok hℓ (by norm_num) hNeg (by norm_num)) le_rfl)
    (KEOK.struct (Q := fun _ _ => True) _ rfl (fun _ _ => trivial))) (by omega)
  rcases ρ with _ | ⟨act, _ | ⟨po, _ | ⟨top, ρs⟩⟩⟩
  unfold TrkPre Pre3 Pre2 StepPre at hp
  obtain ⟨⟨⟨⟨⟨_, _, t, _, ht⟩, _⟩, htop⟩, _⟩, _⟩ := hp
  have hi : (ρs.get .zero).1 ≤ 2 ^ (w - 2) := qenc_idx_le ht
  change top = (topE (MP := mpArgsOfBundle MP) Γ').eval ρs at htop
  subst htop
  change Fits w (nInstOf S (onlineClampedBudget b) qStart + 1 + (ρs.get .zero).1)
  have hK : nInstOf S (onlineClampedBudget b) qStart ≤ qStart := Nat.min_le_left _ _
  have hQ : qStart ≤ kindQTot b qStart qs := by unfold kindQTot; omega
  have hw : 64 ≤ w := hWin.1
  have h4 : 2 ^ w = 2 ^ (w - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hA : 1 ≤ 2 ^ (w - 2) := Nat.one_le_two_pow
  have hX : nInstOf S (onlineClampedBudget b) qStart + 1 + (ρs.get .zero).1 ≤
      qStart + 1 + 2 ^ (w - 2) := Nat.add_le_add (Nat.add_le_add_right hK 1) hi
  refine lt_of_le_of_lt hX ?_
  have hF' : qStart + kindQTot b qStart qs + 2 ^ 33 < 2 ^ (w - 2) * 4 := h4 ▸ hFq
  rw [h4]
  generalize 2 ^ (w - 2) = a at hA hF' ⊢
  omega

end Main

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack
