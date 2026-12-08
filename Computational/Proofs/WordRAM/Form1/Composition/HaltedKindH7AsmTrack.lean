/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`TrackFuel` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue
-- proof-setup: allow-public-import (`SpqrQryOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
-- proof-setup: allow-public-import (`isStruct` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Spqr
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Tracker-lookup glue fuel of the halted DR step (`HaltedKindH7AsmTrack`, #67 H7 assembly)

Untrusted, proofs only. Proves `trackFuel`: `TrackFuel … (2 * BqNeg + trackK)` from the
`spqrNegotiateInit` query premise at width `6100000`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs)
open CryptoVerification.E2E.Abstract (ModelPrimBundle)
open _root_.ReductionDsl (BV256 Env Expr Ty atomicE2EOps atomicSig)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpSer e2eOpSer_bits
  sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.mono KEOK.struct
  isStruct isStruct_fits isStruct_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj (KEOK.snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK bLen spqrAOp
  spqrAOp_tabled spqrKTag)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (fits_of_lt64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Spqr (KEOK.ofStatic_true
  KEOK.spqrTabledD PureBnd)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sessDomTy sessDom_noTbl sessOpTagBits)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed initKemFailSessionTrackE
  initKemFailTrackE initV1BraidStE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListGetOptE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (nInstOf topE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue (Pre2 Pre3 StepPre
  TrackFuel TrkPre)

/-- Static work of one braid argument `(u8 1, (u32 dir, bv256ToBytes32 key))`. -/
@[expose] def trkArgC : ℕ := 2 ^ 20

/-- Static work of one `bytesLit 32 []` fallback. -/
@[expose] def trkLitC : ℕ := 2 ^ 16

/-- Total budget of `trackE` beyond the two `spqrNegotiateInit` queries. -/
@[expose] def trackK : ℕ := 2 ^ 23

private theorem negInit_toQ_len (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrNegotiateInit)).denote) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrNegotiateInit) x)).length ≤ 62 + bLen ℓ Pt x.2.2 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .spqrNegotiateInit) (spqrAOp_tabled S ℓ Pt MP .spqrNegotiateInit) rfl x)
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
    change (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ aEnc ℓ Pt (.bytes 32) x.2.2)).length = _
    simp only [bLen, List.length_append]
  have h8 := encode_bv_length x.1; have h32 := encode_bv_length x.2.1
  change ([false, true] ++ sessOpTagBits (.spqr .spqrNegotiateInit) ++
    ((sessDomTy ℓ Pt (.spqr .spqrNegotiateInit)).bitCodec
      (sessDom_noTbl (.spqr .spqrNegotiateInit))).encode x).length ≤ _
  simp only [List.length_append, List.length_cons, List.length_nil, hdom]; omega

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
/-- The `u64Lit 1` tracker epoch. -/
theorem u64_keok {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P ((EMB).pureE (.u64Lit 1#64) .unit : AE Γ _)
      (fun _ _ => True) trkLitC :=
  KEOK.ofStatic_true hWin _ rfl (by unfold trkLitC; norm_num)

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
/-- Generic op-free leaf (zero work). -/
theorem noop_keok {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : AE Γ t) (h0 : ExprOps (fun _ => False) e) {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → exprFitsW w (aEnc ℓ Pt) e ρ) (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  have hpure : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  refine KEOK.pure e hpure (fun ρ hp _ => (exprFitsW_pureifyExpr e hpure ρ).2 (hfits ρ hp))
    (fun ρ hp _ => hq ρ hp) (fun ρ _ _ => ?_)
  rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)]; exact Nat.zero_le B

omit [DecidableEq Pt] [Inhabited Pt] in
/-- One initial V1 braid state (`initV1BraidStE`): one tabled `spqrNegotiateInit`. -/
theorem braid_keok [Inhabited Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {N BqNeg : ℕ}
    (hNeg : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrNegotiateInit N BqNeg) (hN : 351 ≤ N)
    (isAlice : Bool) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (initV1BraidStE EMB isAlice .v0 : AE (BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) _)
      (fun _ _ => True) (trkArgC + BqNeg + trkLitC) := by
  unfold initV1BraidStE
  have hlit : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {P' : Env Γ' → Prop},
      KEOK S ℓ w cap MP hWin qc Q_dom P' ((EMB).pureE (.bytesLit 32 []) .unit : AE Γ' _)
        (fun _ _ => True) trkLitC :=
    fun {_ _} => KEOK.ofStatic_true hWin _ rfl (by unfold trkLitC; norm_num)
  refine KEOK.caseOpt (Q := fun _ _ => True) (Bbody := trkLitC)
    (KEOK.snd (KEOK.spqrTabledD hWin hℓ hcap .spqrNegotiateInit hNeg _
      (((PureBnd.ofStatic hWin _ (B := 67200) (by cases isAlice <;> rfl)).mono
        (by unfold trkArgC; norm_num)).toKEOK_post
        (Q := fun _ (x : (_root_.ReductionDsl.AtomicSpqrKemOp.dom ℓ Pt .spqrNegotiateInit).denote) =>
          bLen ℓ Pt x.2.2 ≤ 289) fun ρ _ => by
        show (aEnc ℓ Pt (.bytes 32) (CryptoGames.HMAC.keyToBytes32 (ρ.get .zero))).length ≤ 289
        rw [aEnc_bytes_length]; have : (CryptoGames.HMAC.keyToBytes32 (ρ.get .zero)).length = 32 := by
          simp [CryptoGames.HMAC.keyToBytes32]
        omega)
      (fun _ x _ hx => (negInit_toQ_len S ℓ w Pt MP hWin x).trans (by omega))
      (Q := fun _ _ => True) (fun _ _ _ _ _ _ => trivial)))
    hlit ?_
  exact KEOK.mono (KEOK.caseOpt (Qe := fun _ _ => True) (Be := 0) (Bbody := trkLitC)
    (KEOK.struct _ rfl fun _ _ => trivial) hlit (KEOK.struct _ rfl fun _ _ => trivial)) (by omega)

omit [DecidableEq Pt] [Inhabited Pt] in
/-- The fresh tracker `initTrackZeroE` (two braids). -/
theorem initTrackZero_keok [Inhabited Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {N BqNeg : ℕ}
    (hNeg : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrNegotiateInit N BqNeg) (hN : 351 ≤ N)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (initKemFailSessionTrackE EMB ((EMB).pureE (.bv256Lit 0#256) .unit) : AE Γ _)
      (fun _ _ => True) (2 * BqNeg + trackK) := by
  unfold initKemFailSessionTrackE initKemFailTrackE
  refine KindOK.conseq (KEOK.pair (KEOK.letE (Qb := fun _ _ => True)
    (KEOK.ofStatic_true (B' := trkLitC) hWin _ rfl (by unfold trkLitC; norm_num))
    (KindOK.conseq (KEOK.pair u64_keok (KEOK.pair (KEOK.struct (Q := fun _ _ => True) (B := 0) _ rfl fun _ _ => trivial)
      (KEOK.pair (KEOK.pair (braid_keok hℓ hcap hNeg hN true) (braid_keok hℓ hcap hNeg hN false))
        (noop_keok (Q := fun _ _ => True) (B := 0) _ (by simp [ExprOps]) (fun _ _ => by simp [exprFitsW]; exact fits_of_lt64 hWin (by norm_num))
          fun _ _ => trivial))))
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    (noop_keok (Q := fun _ _ => True) (B := 0) _ (by simp [ExprOps]) (fun _ _ => by simp [exprFitsW]) fun _ _ => trivial))
    (fun _ h => h) (fun _ _ _ _ => trivial) ?_
  have e1 : trkArgC = 1048576 := by norm_num [trkArgC]
  have e2 : trkLitC = 65536 := by norm_num [trkLitC]
  have e3 : trackK = 8388608 := by norm_num [trackK]
  rw [e1, e2, e3]; clear hNeg hℓ hcap hN e1 e2 e3; omega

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
  · have hFle : ∀ m, m ≤ K + 1 + iE.eval ρ → Fits w m := fun m hm => lt_of_le_of_lt hm (hF ρ hp)
    simp only [atomicListGetOptE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get,
      isStruct_fits w _ lE ρ hl, isStruct_fits w _ iE ρ hi, true_and, and_true]
    refine ⟨hFle K (by omega), hFle 0 (by omega), fun j _ _ => ?_⟩
    rw [foldr_cnt_fst]
    have hc : (List.drop (j + 1) (List.take K (lE.eval ρ))).length ≤ K := by
      simp only [List.length_drop]; have := List.length_take_le K (lE.eval ρ); omega
    exact ⟨⟨hFle 1 (by omega), hFle _ (by omega)⟩, ⟨⟨hFle 1 (by omega), hFle _ (by omega)⟩,
      hFle _ (by omega)⟩, by split <;> trivial⟩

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
    (getOpt_keok (nInstOf S (onlineClampedBudget b) qStart) _ _ rfl rfl fun ρ hp => ?_)
    (KindOK.conseq (initTrackZero_keok hℓ (by norm_num) hNeg (by norm_num))
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (KEOK.struct _ rfl fun _ _ => trivial)) (by omega)
  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨top, ρs⟩⟩⟩
  unfold TrkPre Pre3 Pre2 StepPre at hp
  obtain ⟨⟨⟨⟨⟨_, _, _, _, ht⟩, _⟩, htop⟩, _⟩, _⟩ := hp
  have hi : (ρs.get .zero).1 ≤ 2 ^ (w - 2) := qenc_idx_le ht
  change top = (topE (MP := mpArgsOfBundle MP) Γ').eval ρs at htop; subst htop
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
  rw [h4]; generalize 2 ^ (w - 2) = a at hA hF' ⊢; omega

end Main

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack
