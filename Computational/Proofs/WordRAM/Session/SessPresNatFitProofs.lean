/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import natFieldsFit/dslMaps/v1SessionRedsHaltedClamped appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import AllGameQueries appears in public signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForge
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicSoundness
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedHalt

/-!
# Unconditional `.nat`-leaf width preservation (`natFieldsFit`) for FS and SM self-reductions

**Not trusted.** Discharges 6 of the 16 `.nat`-leaf width preservation obligations in
`LinkInst.SessPresNatFit` unconditionally:

* **3 `FsPres` reductions** (`pubRed`, `slotSaltRed`, `slotWireRed`) on `fsCostedRedsInst`
  (`v1SessionRedsHaltedClamped_fs`):
  - `pubRed` forwards `hdr` (`hdr.1 < 2 ^ w`) and `c` (`c.1 < 2 ^ w`) verbatim from incoming
    `FsG` queries;
  - `slotSaltRed` and `slotWireRed` forward `slotAd` (`slotIdx < 2 ^ w`, `hdr.1 < 2 ^ w`) verbatim
    from incoming `SlotG` queries in `querySlotEncC` / `querySlotDecC`.
* **All 3 SM self-reductions** (`fig8.challSim`, `fig8.privRedB`, `challSimDF`) on
  `v1SessionRedsHaltedClamped`:
  - simulated `.tr` / `.ch` / `.cr` target queries have no `.nat` leaves (`natFieldsFit = True`),
    and `.dl` / `.ij` / `.df` target queries forward ciphertexts verbatim from incoming queries.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (pubRed pubRedImpl)
open CryptoGames.LibsignalSM (Fig8Adv lBlank)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lPubOf)
open CryptoGames.Ratchet.LibsignalInst.Costed (otImplDecC otImplEncC querySlotDecC querySlotEncC
  sampleSlotIdealC sampleSlotMsgKeyC sampleSlotSeedC slotKeyOfC slotRedDecC slotRedEncC
  slotRedHandleC slotSaltDecC slotSaltEncC slotSaltInitC slotSaltRedProg)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoGames.SM.Construction (Header)
open CryptoGames.SM.Construction.DeliverForge (challSimDF'Paper simChallDF'Paper simCoinsDF
  simCorrDFPaper simDeliverDF simDeliverForgeDF simImplDF'Paper simInjectDF simOraclesDF'Paper
  simTransmitDF'Paper)
open CryptoGames.SM.Thm1 (Mirror challSim)
open CryptoGames.SM.ThmB (privRedB)
open CryptoVerification.E2E (Fig8AdvDF SlotAdv idsOf ratchetFsAdapterBudgetN
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw
  v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedRaw_fig8 v1SessionRedsPaper_challSimDF_eval)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SlotG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv LCt evalTwoStage1 pubToAD)
open CryptoVerification.LibsignalSpqrV1 (Bytes MlKem)
open MainSecurity (RAMWidthOK ramTime ramTimeK)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Mid Ops PlainT Sig
  TwoStageCostedReduction Ty UniformSamplerTag Var anyML atomicSig consumeFirstML fig8PubAdV fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF findML foldML fsaeadPubCodec
  fsaeadRatchetCodec handlerImpl iterM lctV lpubT lpubV mapML runFuel slotAdOfV slotAdV
  slotOtccaCodec slotOtccaTargetIface wireSaltCtT wireSaltCtV)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness fsCostedRedsInst
  fsSlotSaltRedAtomic fsSlotWireRedAtomic slotSwMacroBundle swBaseTy)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compWkTop1_eval
  compilePureComp compilePureExpr mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec sampleIdealComp
  sampleMsgKeyComp sampleU64Comp)
open Computational.Proofs.ReductionDsl.FsAtomicSoundness (fsPubRedAtomic_eval_eq)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed mapTy)
open Computational.Proofs.SessionCostedFig8.Bundles (compileSmAtomic compileSmDFAtomic fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.BundlesEval (fig8RedsInst_challSim_eval
  fig8RedsInst_privRedB_eval)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds
  clampSessionCostedReductionFamily_of_gt clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)

namespace Computational.Proofs.WordRAM.Session.SessPresNatFitProofs

/-! ## 1. `RAMWidthOK` arithmetic consequences -/

/-- `RAMWidthOK w T n` implies `T < 2 ^ w`. -/
theorem lt_two_pow_of_ramWidthOK {w T n : ℕ} (hW : RAMWidthOK w T n) : T < 2 ^ w := by
  unfold RAMWidthOK at hW
  have hlt : Nat.log 2 ((T + n + 1) * (w + 1)) < w := by omega
  have hp := Nat.lt_pow_of_log_lt (by decide : 1 < 2) hlt
  have hle : T + n + 1 ≤ (T + n + 1) * (w + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  omega

/-- Under `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, the maximum hybrid slot index
`fsQ q + maxForwardJumps + 2` fits strictly in `< 2 ^ w`. -/
theorem fsSlotBound_lt_two_pow_of_ramWidthOK {ℓ w n qep q : ℕ}
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    fsQ q + maxForwardJumps + 2 < 2 ^ w := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have hAdap : 2 ^ 24 * (q + 3) ≤ ratchetFsAdapterBudgetN (q + 2) (qep + 1) := by
    unfold ratchetFsAdapterBudgetN
    omega
  have hTime : ratchetFsAdapterBudgetN (q + 2) (qep + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK
    omega
  have hFsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hMj : maxForwardJumps = 25000 := rfl
  omega

/-! ## 2. Exact `.nat`-leaf characterizations for `TargetCodecs` -/

section CodecNatLeaves

variable {ℓ : ℕ} {Pt : Type} {w : ℕ}

@[simp] private theorem natLeavesFit_opt_base {S : Sig} (b : S.Base) (x : Option (S.den b)) :
    Ty.NatLeavesFit w (.opt (.base b)) x := by
  cases x <;> trivial

@[simp] private theorem natLeavesFit_plainT (m : Plain ℓ) :
    Ty.NatLeavesFit w (PlainT (ℓ := ℓ) (Pt := Pt)) m := by
  dsimp only [PlainT, Ty.NatLeavesFit]

private theorem natLeavesFit_lpubT (p : LibsignalMsgPublicPart) :
    Ty.NatLeavesFit w (lpubT (ℓ := ℓ) (Pt := Pt)) (lpubV p) := by
  dsimp only [lpubV, Ty.NatLeavesFit]
  exact ⟨trivial, trivial, trivial, natLeavesFit_opt_base _ _⟩

theorem natFieldsFit_fsaeadPub_tr (h : Header Pt) (pm : LibsignalMsgPublicPart × Plain ℓ) :
    natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc
      (.inl (.inl (.inl (.inl (.inl (h, pm)))))) ↔ h.1 < 2 ^ w := by
  rcases pm with ⟨p, m⟩
  simp [natFieldsFit, Ty.NatLeavesFit]

theorem natFieldsFit_fsaeadPub_ch (h : Header Pt)
    (pm0 pm1 : LibsignalMsgPublicPart × Plain ℓ) :
    natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc
      (.inl (.inl (.inl (.inl (.inr (h, (pm0, pm1))))))) ↔ h.1 < 2 ^ w := by
  rcases pm0 with ⟨p0, m0⟩; rcases pm1 with ⟨p1, m1⟩
  simp [natFieldsFit, Ty.NatLeavesFit]

theorem natFieldsFit_fsaeadPub_dl (h : Header Pt) (c : ℕ × LCt) :
    natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc
      (.inl (.inr (h, c))) ↔ h.1 < 2 ^ w ∧ c.1 < 2 ^ w := by
  simp [natFieldsFit, lctV, Ty.NatLeavesFit]

theorem natFieldsFit_fsaeadPub_ij (h : Header Pt) (c : ℕ × LCt) :
    natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc
      (.inr (h, c)) ↔ h.1 < 2 ^ w ∧ c.1 < 2 ^ w := by
  simp [natFieldsFit, lctV, Ty.NatLeavesFit]

theorem natFieldsFit_fsaeadRatchet_tr (a : Header Pt × LibsignalMsgPublicPart) (m : Plain ℓ) :
    natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc
      (.inl (.inl (.inl (.inl (.inl (a, m)))))) ↔ a.1.1 < 2 ^ w := by
  simp [natFieldsFit, fig8PubAdV, Ty.NatLeavesFit]

theorem natFieldsFit_fsaeadRatchet_ch (a : Header Pt × LibsignalMsgPublicPart) (m0 m1 : Plain ℓ) :
    natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc
      (.inl (.inl (.inl (.inl (.inr (a, (m0, m1))))))) ↔ a.1.1 < 2 ^ w := by
  simp [natFieldsFit, fig8PubAdV, Ty.NatLeavesFit]

theorem natFieldsFit_fsaeadRatchet_cs :
    natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc
      (.inl (.inl (.inl (.inr ())))) := trivial

theorem natFieldsFit_fsaeadRatchet_cr :
    natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc
      (.inl (.inl (.inr ()))) := trivial

theorem natFieldsFit_fsaeadRatchet_dl (a : Header Pt × LibsignalMsgPublicPart) (c : ℕ × LCt) :
    natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc
      (.inl (.inr (a, c))) ↔ a.1.1 < 2 ^ w ∧ c.1 < 2 ^ w := by
  simp [natFieldsFit, fig8PubAdV, lctV, Ty.NatLeavesFit]

theorem natFieldsFit_fsaeadRatchet_ij (a : Header Pt × LibsignalMsgPublicPart) (c : ℕ × LCt) :
    natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc
      (.inr (a, c)) ↔ a.1.1 < 2 ^ w ∧ c.1 < 2 ^ w := by
  simp [natFieldsFit, fig8PubAdV, lctV, Ty.NatLeavesFit]

theorem natFieldsFit_slotOtcca_enc (a : ℕ × (Header Pt × LibsignalMsgPublicPart)) (m : Plain ℓ) :
    natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc (.inl (a, m)) ↔
      a.1 < 2 ^ w ∧ a.2.1.1 < 2 ^ w := by
  simp [natFieldsFit, slotAdV, fig8PubAdV, Ty.NatLeavesFit]

theorem natFieldsFit_slotOtcca_dec (a : ℕ × (Header Pt × LibsignalMsgPublicPart)) (c : LCt) :
    natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc (.inr (a, c)) ↔
      a.1 < 2 ^ w ∧ a.2.1.1 < 2 ^ w := by
  simp [natFieldsFit, slotAdV, fig8PubAdV, Ty.NatLeavesFit]

theorem natFieldsFit_fig8Sm_tr (p : Party) (pm : LibsignalMsgPublicPart × Plain ℓ)
    (r : Option (BitVec 256)) :
    natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc
      (.inl (.inl (.inl (.inl (p, pm, r))))) := by
  rcases pm with ⟨pub, m⟩
  refine ⟨trivial, ⟨natLeavesFit_lpubT pub, natLeavesFit_plainT m⟩, ?_⟩
  cases r <;> trivial

theorem natFieldsFit_fig8Sm_ch (p : Party) (pm0 pm1 : LibsignalMsgPublicPart × Plain ℓ)
    (r : Option (BitVec 256)) :
    natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc
      (.inl (.inl (.inl (.inr (p, pm0, pm1, r))))) := by
  rcases pm0 with ⟨pub0, m0⟩; rcases pm1 with ⟨pub1, m1⟩
  refine ⟨trivial, ⟨natLeavesFit_lpubT pub0, natLeavesFit_plainT m0⟩,
    ⟨natLeavesFit_lpubT pub1, natLeavesFit_plainT m1⟩, ?_⟩
  cases r <;> trivial

theorem natFieldsFit_fig8Sm_cr (p : Party) :
    natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc (.inr p) :=
  trivial

theorem natFieldsFit_fig8SmDF_tr (p : Party) (pm : LibsignalMsgPublicPart × Plain ℓ)
    (r : Option (BitVec 256)) :
    natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc
      (.inl (.inl (.inl (.inl (.inl (p, pm, r)))))) := by
  rcases pm with ⟨pub, m⟩
  refine ⟨trivial, ⟨natLeavesFit_lpubT pub, natLeavesFit_plainT m⟩, ?_⟩
  cases r <;> trivial

theorem natFieldsFit_fig8SmDF_cr (p : Party) :
    natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc (.inl (.inr p)) :=
  trivial

end CodecNatLeaves

/-! ## 3. Generic `AllGameQueries` combinators -/

section AllGameQueriesCombinators

theorem allGameQueries_bind {κ α β : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    {x : OracleComp (unifSpec + G) α} {k : α → OracleComp (unifSpec + G) β}
    (hx : AllGameQueries P x) (hk : ∀ a, AllGameQueries P (k a)) :
    AllGameQueries P (x >>= k) := by
  induction x using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a
  | query_bind qy _ ih =>
    rcases qy with u | t <;> simp only [AllGameQueries, bind_assoc, construct_query_bind] at hx ih ⊢
    · exact fun v => ih v (hx v)
    · exact ⟨hx.1, fun v => ih v (hx.2 v)⟩

theorem allGameQueries_map {κ α β : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    (f : α → β) {oa : OracleComp (unifSpec + G) α} (h : AllGameQueries P oa) :
    AllGameQueries P (f <$> oa) := by
  rw [map_eq_bind_pure_comp]; exact allGameQueries_bind h fun _ => trivial

theorem allGameQueries_mono {κ α : Type} {G : OracleSpec κ}
    {P Q : G.Domain → Prop} (hPQ : ∀ t, P t → Q t)
    {oa : OracleComp (unifSpec + G) α} (h : AllGameQueries P oa) :
    AllGameQueries Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind qy _ ih =>
    rcases qy with u | t
    · exact fun v => ih v (h v)
    · exact ⟨hPQ t h.1, fun v => ih v (h.2 v)⟩

private theorem allGameQueries_coin {κ : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    (n : ℕ) : AllGameQueries P (query (spec := unifSpec + G) (.inl n)) := by
  change AllGameQueries P (liftM ((unifSpec + G).query (.inl n)))
  rw [← bind_pure (liftM ((unifSpec + G).query (.inl n)))]
  exact fun _ => trivial

theorem allGameQueries_query_inr {κ : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    (t : G.Domain) (ht : P t) :
    AllGameQueries P (query (spec := unifSpec + G) (.inr t)) := by
  change AllGameQueries P (liftM ((unifSpec + G).query (.inr t)))
  rw [← bind_pure (liftM ((unifSpec + G).query (.inr t)))]
  exact ⟨ht, fun _ => trivial⟩

theorem allGameQueries_map_query_inr {κ β : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    (t : G.Domain) (f : G.Range t → β) (ht : P t) :
    AllGameQueries P (f <$> (liftM ((unifSpec + G).query (.inr t)) : OracleComp (unifSpec + G) _)) :=
  allGameQueries_map f (allGameQueries_query_inr t ht)

private theorem allGameQueries_liftP {S : Sig} {κ α : Type} {G : OracleSpec κ}
    {I : Iface S (unifSpec + G)}
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G) (.inl n))
    (P : G.Domain → Prop) (p : ProbComp α) :
    AllGameQueries P (I.liftP p) := by
  unfold Iface.liftP
  induction p using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind n _ ih =>
    rw [simulateQ_query_bind]
    exact allGameQueries_bind (by simpa [hfwd n] using allGameQueries_coin (G := G) (P := P) n) ih

private theorem allGameQueries_probComp_liftM {κ α : Type} {G : OracleSpec κ}
    (P : G.Domain → Prop) (p : ProbComp α) :
    AllGameQueries P (liftM p : OracleComp (unifSpec + G) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind n mx ih =>
    change AllGameQueries P
      (query (spec := unifSpec + G) (.inl n) >>= fun u => (liftM (mx u) : OracleComp (unifSpec + G) α))
    exact allGameQueries_bind (allGameQueries_coin n) ih

private theorem allGameQueries_simulateQ_state {κ₁ κ₂ σ α : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂}
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (impl : QueryImpl (unifSpec + G₁) (StateT σ (OracleComp (unifSpec + G₂))))
    (hCoin : ∀ n s, AllGameQueries P₂ ((impl (.inl n)).run s))
    (hGame : ∀ t s, P₁ t → AllGameQueries P₂ ((impl (.inr t)).run s))
    {oa : OracleComp (unifSpec + G₁) α} (hoa : AllGameQueries P₁ oa) :
    ∀ s : σ, AllGameQueries P₂ ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; trivial
  | query_bind qy _ ih =>
    intro s; rw [simulateQ_query_bind, StateT.run_bind]
    rcases qy with n | t <;> simp only [AllGameQueries, construct_query_bind] at hoa
    · exact allGameQueries_bind (hCoin n s) fun p => ih p.1 (hoa p.1) p.2
    · exact allGameQueries_bind (hGame t s hoa.1) fun p => ih p.1 (hoa.2 p.1) p.2

private theorem allGameQueries_iterM {κ α : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    {f : α → OracleComp (unifSpec + G) α} (hf : ∀ a, AllGameQueries P (f a)) :
    ∀ (m : ℕ) (a : α), AllGameQueries P (iterM f m a)
  | 0, _ => trivial
  | m + 1, a => allGameQueries_bind (hf a) (allGameQueries_iterM hf m)

private theorem allGameQueries_findML {κ α : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    {p : α → OracleComp (unifSpec + G) Bool} (hp : ∀ x, AllGameQueries P (p x)) :
    ∀ xs : List α, AllGameQueries P (findML p xs)
  | [] => trivial
  | x :: xs => allGameQueries_bind (hp x) fun b => by cases b <;> [exact allGameQueries_findML hp xs; exact trivial]

private theorem allGameQueries_anyML {κ α : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    {p : α → OracleComp (unifSpec + G) Bool} (hp : ∀ x, AllGameQueries P (p x)) :
    ∀ xs : List α, AllGameQueries P (anyML p xs)
  | [] => trivial
  | x :: xs => allGameQueries_bind (hp x) fun b => by cases b <;> [exact allGameQueries_anyML hp xs; exact trivial]

private theorem allGameQueries_mapML {κ α β : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    {f : α → OracleComp (unifSpec + G) β} (hf : ∀ x, AllGameQueries P (f x)) :
    ∀ xs : List α, AllGameQueries P (mapML f xs)
  | [] => trivial
  | x :: xs => allGameQueries_bind (hf x) fun _ => allGameQueries_bind (allGameQueries_mapML hf xs) fun _ => trivial

private theorem allGameQueries_consumeFirstML {κ α : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    {p : α → OracleComp (unifSpec + G) Bool} (hp : ∀ x, AllGameQueries P (p x)) (mk : α → α) :
    ∀ xs : List α, AllGameQueries P (consumeFirstML p mk xs)
  | [] => trivial
  | x :: xs => allGameQueries_bind (hp x) fun b => by
    cases b <;> [exact allGameQueries_bind (allGameQueries_consumeFirstML hp mk xs) fun _ => trivial; exact trivial]

private theorem allGameQueries_foldML {κ α β : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    {f : α → β → OracleComp (unifSpec + G) β} (hf : ∀ x b, AllGameQueries P (f x b)) :
    ∀ (b : β) (xs : List α), AllGameQueries P (foldML f b xs)
  | _, [] => trivial
  | b, x :: xs => allGameQueries_bind (hf x b) fun b' => allGameQueries_foldML hf b' xs

/-- Any `Comp` whose static target-query count `queries (fun _ => 1) (fun _ => 0)` is `0` trivially
satisfies `AllGameQueries P` for every predicate `P`. -/
theorem allGameQueries_comp_of_queries_zero {S : Sig} {O : Ops S} {κ : Type}
    {G : OracleSpec κ} {I : Iface S (unifSpec + G)}
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G) (.inl n))
    (P : G.Domain → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 →
      ∀ ρ : Env Γ, AllGameQueries P (c.eval ρ)
  | _, _, .ret _, _, _ => trivial
  | _, _, .bind c k, hq, ρ => by
    simp only [Comp.queries, Nat.add_eq_zero_iff] at hq
    exact allGameQueries_bind
      (allGameQueries_comp_of_queries_zero hfwd P c hq.1 ρ)
      (fun x => allGameQueries_comp_of_queries_zero hfwd P k hq.2 (.cons x ρ))
  | _, _, .ite b c d, hq, ρ => by
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
    simp only [Comp.eval]
    split_ifs
    · exact allGameQueries_comp_of_queries_zero hfwd P c hq.1 ρ
    · exact allGameQueries_comp_of_queries_zero hfwd P d hq.2 ρ
  | _, _, .caseOpt e n s, hq, ρ => by
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
    simp only [Comp.eval]
    cases e.eval ρ with
    | none => exact allGameQueries_comp_of_queries_zero hfwd P n hq.1 ρ
    | some x => exact allGameQueries_comp_of_queries_zero hfwd P s hq.2 (.cons x ρ)
  | _, _, .caseSum e l r, hq, ρ => by
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
    simp only [Comp.eval]
    cases e.eval ρ with
    | inl x => exact allGameQueries_comp_of_queries_zero hfwd P l hq.1 (.cons x ρ)
    | inr y => exact allGameQueries_comp_of_queries_zero hfwd P r hq.2 (.cons y ρ)
  | _, _, .sample s e, _, ρ => allGameQueries_liftP hfwd P (I.smp.samp s (e.eval ρ))
  | _, _, .query _ _, hq, _ => by simp [Comp.queries] at hq
  | _, _, .iter m e body, hq, ρ => by
    cases m with
    | zero => simp [Comp.eval, iterM, AllGameQueries]
    | succ m' =>
      simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
      exact allGameQueries_iterM
        (fun a => allGameQueries_comp_of_queries_zero hfwd P body hq (.cons a ρ))
        (m' + 1) (e.eval ρ)
  | _, _, .findM K l p, hq, ρ => by
    cases K with
    | zero => simp [Comp.eval, findML, AllGameQueries]
    | succ K' =>
      simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
      exact allGameQueries_findML
        (fun x => allGameQueries_comp_of_queries_zero hfwd P p hq (.cons x ρ))
        ((l.eval ρ).take (K' + 1))
  | _, _, .anyM K l p, hq, ρ => by
    cases K with
    | zero => simp [Comp.eval, anyML, AllGameQueries]
    | succ K' =>
      simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
      exact allGameQueries_anyML
        (fun x => allGameQueries_comp_of_queries_zero hfwd P p hq (.cons x ρ))
        ((l.eval ρ).take (K' + 1))
  | _, _, .mapM K l f, hq, ρ => by
    cases K with
    | zero => simp [Comp.eval, mapML, AllGameQueries]
    | succ K' =>
      simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
      exact allGameQueries_mapML
        (fun x => allGameQueries_comp_of_queries_zero hfwd P f hq (.cons x ρ))
        ((l.eval ρ).take (K' + 1))
  | _, _, .consumeFirstM K l p mk, hq, ρ => by
    cases K with
    | zero => simp [Comp.eval, consumeFirstML, AllGameQueries]
    | succ K' =>
      simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
      exact allGameQueries_consumeFirstML
        (fun x => allGameQueries_comp_of_queries_zero hfwd P p hq (.cons x ρ))
        (fun x => mk.eval (.cons x ρ)) ((l.eval ρ).take (K' + 1))
  | _, _, .foldM K l z f, hq, ρ => by
    cases K with
    | zero => simp [Comp.eval, foldML, AllGameQueries]
    | succ K' =>
      simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
      exact allGameQueries_foldML
        (fun x acc => allGameQueries_comp_of_queries_zero hfwd P f hq (.cons x (.cons acc ρ)))
        (z.eval ρ) ((l.eval ρ).take (K' + 1))

theorem queries_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {wTag : I.Tag → ℕ} {wSamp : I.smp.Samp → ℕ} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      (c.renameM ξ).queries wTag wSamp = c.queries wTag wSamp
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, ξ, _, .bind c k => by simp [Comp.renameM, Comp.queries, queries_renameM ξ c, queries_renameM _ k]
  | _, _, ξ, _, .ite _ c d => by simp [Comp.renameM, Comp.queries, queries_renameM ξ c, queries_renameM ξ d]
  | _, _, ξ, _, .caseOpt _ n s => by simp [Comp.renameM, Comp.queries, queries_renameM ξ n, queries_renameM _ s]
  | _, _, _, _, .caseSum _ l r => by simp [Comp.renameM, Comp.queries, queries_renameM _ l, queries_renameM _ r]
  | _, _, _, _, .iter _ _ body | _, _, _, _, .findM _ _ body | _, _, _, _, .anyM _ _ body
  | _, _, _, _, .mapM _ _ body | _, _, _, _, .consumeFirstM _ _ body _ | _, _, _, _, .foldM _ _ _ body => by
    simp [Comp.renameM, Comp.queries, queries_renameM _ body]

theorem queries_compilePureComp_eq_zero {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (hsmp : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 →
      (compilePureComp M c).queries (fun _ => 1) (fun _ => 0) = 0
  | _, _, .ret _, _ => rfl
  | _, _, .sample s _, _ => by
    simp only [compilePureComp, Comp.queries, compWkTop1, queries_renameM, hsmp s, Nat.zero_add]
  | _, _, .query _ _, hq => by simp [Comp.queries] at hq
  | _, _, .bind c k, hq => by
    simp only [Comp.queries, Nat.add_eq_zero_iff] at hq
    simp [compilePureComp, Comp.queries, queries_compilePureComp_eq_zero M hsmp c hq.1,
      queries_compilePureComp_eq_zero M hsmp k hq.2]
  | _, _, .ite _ c d, hq | _, _, .caseOpt _ c d, hq | _, _, .caseSum _ c d, hq => by
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
    simp [compilePureComp, Comp.queries, queries_compilePureComp_eq_zero M hsmp c hq.1,
      queries_compilePureComp_eq_zero M hsmp d hq.2]
  | _, _, .iter m _ p, hq | _, _, .findM m _ p, hq | _, _, .anyM m _ p, hq
  | _, _, .mapM m _ p, hq | _, _, .consumeFirstM m _ p _, hq | _, _, .foldM m _ _ p, hq => by
    cases m with
    | zero => simp [compilePureComp, Comp.queries]
    | succ _ =>
      simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
      simp [compilePureComp, Comp.queries, queries_compilePureComp_eq_zero M hsmp p hq]

/-- One-stage `CostedReduction.eval` preserves `AllGameQueries` from `P_in` to `P_out` whenever
`init`, `finish`, and `handle` (on `P_in` queries) emit only `P_out` game queries. -/
theorem allGameQueries_eval_of_handle {S : Sig} {O : Ops S} {κ₁ κ₂ : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂}
    {I : Iface S (unifSpec + G₂)} {Cd : GameCodec S G₁}
    {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G₁ Cd rIn aIn aOut out)
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (hInit : ∀ ρ, AllGameQueries P₂ (R.init.eval ρ))
    (hHandle : ∀ s t, P₁ t → AllGameQueries P₂ (R.handle.eval (.cons s (.cons (Cd.qenc t) .nil))))
    (hFinish : ∀ ρ, AllGameQueries P₂ (R.finish.eval ρ))
    (A : aIn.denote → OracleComp (unifSpec + G₁) aOut.denote) (x : rIn.denote)
    (hA : ∀ a, AllGameQueries P₁ (A a)) :
    AllGameQueries P₂ (R.eval A x) := by
  unfold CostedReduction.eval
  refine allGameQueries_bind (hInit (.cons x .nil)) fun ⟨a, s⟩ => ?_
  refine allGameQueries_bind
    (allGameQueries_simulateQ_state R.impl
      (fun n s' => by
        simp only [CostedReduction.impl, handlerImpl, StateT.run_lift, hfwd n]
        exact allGameQueries_bind (allGameQueries_coin n) fun _ => trivial)
      (fun t s' ht => by
        simp only [CostedReduction.impl, handlerImpl, StateT.run, StateT.mk]
        exact allGameQueries_bind (hHandle s' t ht) fun _ => trivial)
      (hA a) s)
    fun ⟨b, s'⟩ => hFinish (.cons s' (.cons b .nil))

private theorem allGameQueries_runFuel {S : Sig} {O : Ops S} {κ₁ κ₂ α : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂}
    {I : Iface S (unifSpec + G₂)} {Cd : GameCodec S G₁} {σ : Ty S}
    (h : Comp O I [σ, Cd.Q] (.prod Cd.R σ))
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (hh : ∀ s t, P₁ t → AllGameQueries P₂ (h.eval (.cons s (.cons (Cd.qenc t) .nil))))
    (dflt : α) {oa : OracleComp (unifSpec + G₁) α} (hoa : AllGameQueries P₁ oa) :
    ∀ (fuel : ℕ) (s : σ.denote), AllGameQueries P₂ (runFuel h dflt oa fuel s) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro fuel s
    simp [runFuel, AllGameQueries]
  | query_bind qy mx ih =>
    intro fuel s
    rcases qy with n | t
    · simp only [AllGameQueries, construct_query_bind] at hoa
      rw [show runFuel h dflt (liftM ((unifSpec + G₁).query (.inl n)) >>= mx) fuel s =
          (I.fwdU n >>= fun u => runFuel h dflt (mx u) fuel s) by
            simp only [runFuel, construct_query_bind],
        hfwd n]
      exact allGameQueries_bind (allGameQueries_coin n) fun u => ih u (hoa u) fuel s
    · simp only [AllGameQueries, construct_query_bind] at hoa
      cases fuel with
      | zero => simp [runFuel, AllGameQueries]
      | succ f =>
        simp only [runFuel, construct_query_bind]
        exact allGameQueries_bind (hh s t hoa.1) fun p => ih (Cd.rdec t p.1) (hoa.2 _) f p.2

private theorem allGameQueries_run1_fin {S : Sig} {O : Ops S} {κ₁ κ₂ : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂}
    {I : Iface S (unifSpec + G₂)} {Cd : GameCodec S G₁}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G₁ Cd rIn aIn aOut ch rIn2 out)
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (hPre : ∀ s t, P₁ t → AllGameQueries P₂ (R.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil))))
    (dflt : aOut.denote)
    (fin : Mid G₁ aOut.denote R.π.denote R.σ.denote ch.denote → OracleComp (unifSpec + G₂) out.denote)
    (hDone : ∀ b s', AllGameQueries P₂ (fin (.done b s')))
    (hPaused : ∀ t c p s' (mx : (unifSpec + G₁).Range (.inr t) → OracleComp (unifSpec + G₁) aOut.denote),
      (∀ u, AllGameQueries P₁ (mx u)) → AllGameQueries P₂ (fin (.paused t c p s' mx)))
    {oa : OracleComp (unifSpec + G₁) aOut.denote}
    (hoa : AllGameQueries P₁ oa) :
    ∀ (f1 : ℕ) (s : R.σ.denote), AllGameQueries P₂ (R.run1 dflt oa f1 s >>= fin) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro f1 s0
    simp only [TwoStageCostedReduction.run1, construct_pure, pure_bind]
    exact hDone b s0
  | query_bind qy mx ih =>
    intro f1 s0
    rcases qy with n | t
    · simp only [AllGameQueries, construct_query_bind] at hoa
      rw [show R.run1 dflt (liftM ((unifSpec + G₁).query (.inl n)) >>= mx) f1 s0 =
          (I.fwdU n >>= fun u => R.run1 dflt (mx u) f1 s0) by
            simp only [TwoStageCostedReduction.run1, construct_query_bind],
        hfwd n, bind_assoc]
      exact allGameQueries_bind (allGameQueries_coin n) fun u => ih u (hoa u) f1 s0
    · simp only [AllGameQueries, construct_query_bind] at hoa
      cases f1 with
      | zero =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, pure_bind]
        exact hDone dflt s0
      | succ f =>
        rw [show R.run1 dflt (liftM ((unifSpec + G₁).query (.inr t)) >>= mx) (f + 1) s0 =
            (R.handlePre.eval (.cons s0 (.cons (Cd.qenc t) .nil)) >>= fun res =>
              match res with
              | .inl (v, s') => R.run1 dflt (mx (Cd.rdec t v)) f s'
              | .inr (c, p, s') => pure (.paused t c p s' mx)) by
              simp only [TwoStageCostedReduction.run1, construct_query_bind]
              exact bind_congr fun res => by rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl,
          bind_assoc]
        refine allGameQueries_bind (hPre s0 t hoa.1) fun res => ?_
        rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
        · exact ih (Cd.rdec t v) (hoa.2 _) f s'
        · simp only [pure_bind]
          exact hPaused t c p s' mx hoa.2

/-- Two-stage `evalTwoStage1` preserves `AllGameQueries` from `P_in` to `P_out` whenever `init`,
`chDone`, `resume`, `handlePost` (on `P_in`), `finish`, and `handlePre` (on `P_in`) emit only
`P_out` game queries. -/
theorem allGameQueries_evalTwoStage1_of_handlePre {S : Sig} {O : Ops S} {κ₁ κ₂ : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂}
    {I : Iface S (unifSpec + G₂)} {Cd : GameCodec S G₁}
    {rIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I G₁ Cd rIn .unit aOut .unit .unit out)
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (hInit : ∀ ρ, AllGameQueries P₂ (R.init.eval ρ))
    (hPre : ∀ s t, P₁ t → AllGameQueries P₂ (R.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil))))
    (hChDone : ∀ ρ, AllGameQueries P₂ (R.chDone.eval ρ))
    (hResume : ∀ ρ, AllGameQueries P₂ (R.resume.eval ρ))
    (hPost : ∀ s t, P₁ t → AllGameQueries P₂ (R.handlePost.eval (.cons s (.cons (Cd.qenc t) .nil))))
    (hFinish : ∀ ρ, AllGameQueries P₂ (R.finish.eval ρ))
    (fuel : ℕ) (dflt : aOut.denote)
    (A : Unit → OracleComp (unifSpec + G₁) aOut.denote) (x : rIn.denote)
    (hA : ∀ a, AllGameQueries P₁ (A a)) :
    AllGameQueries P₂ (evalTwoStage1 R fuel dflt A x) := by
  unfold evalTwoStage1 TwoStageCostedReduction.eval1
  simp only [bind_assoc]
  refine allGameQueries_bind (hInit (.cons x .nil)) fun as => ?_
  rcases as with ⟨a, s⟩
  dsimp only
  refine allGameQueries_run1_fin R hfwd hPre dflt _ (fun b s' => ?_)
    (fun t c p s' mx hmx => ?_) (hA a) fuel s
  · simp only [bind_assoc, pure_bind, TwoStageCostedReduction.eval2]
    exact allGameQueries_bind (hChDone (.cons s' (.cons b .nil))) fun _ =>
      hFinish (.cons s' (.cons b (.cons () .nil)))
  · simp only [pure_bind, TwoStageCostedReduction.eval2]
    exact allGameQueries_bind (hResume (.cons s' (.cons p (.cons () .nil)))) fun vs =>
      allGameQueries_bind
        (allGameQueries_runFuel R.handlePost hfwd hPost dflt (hmx (Cd.rdec t vs.1)) fuel vs.2)
        fun bs => hFinish (.cons bs.2 (.cons bs.1 (.cons () .nil)))

private theorem allGameQueries_cpc_ret {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀}
    {P : G.Domain → Prop} (e : Expr O₀ Γ t) (ρ : Env (mapPureCtx M.baseTy Γ)) :
    AllGameQueries P ((compilePureComp M (.ret e)).eval ρ) :=
  trivial

private theorem allGameQueries_cpc_bind {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {u t : Ty S₀}
    {P : G.Domain → Prop} (c : Comp O₀ I₀ Γ u) (k : Comp O₀ I₀ (u :: Γ) t)
    (ρ : Env (mapPureCtx M.baseTy Γ))
    (hc : AllGameQueries P ((compilePureComp M c).eval ρ))
    (hk : ∀ x, AllGameQueries P ((compilePureComp M k).eval (.cons x ρ))) :
    AllGameQueries P ((compilePureComp M (.bind c k)).eval ρ) :=
  allGameQueries_bind hc hk

private theorem allGameQueries_cpc_callC {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {u t : Ty S₀}
    {P : G.Domain → Prop} (e : Expr O₀ Γ u) (k : Comp O₀ I₀ (u :: Γ) t)
    (ρ : Env (mapPureCtx M.baseTy Γ))
    (hk : AllGameQueries P ((compilePureComp M k).eval (.cons ((compilePureExpr M e).eval ρ) ρ))) :
    AllGameQueries P ((compilePureComp M (.bind (.ret e) k)).eval ρ) := by
  dsimp only [compilePureComp, Comp.eval]
  rw [pure_bind]
  exact hk

private theorem allGameQueries_cpc_ite {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀}
    {P : G.Domain → Prop} (b : Expr O₀ Γ .bool) (c d : Comp O₀ I₀ Γ t)
    (ρ : Env (mapPureCtx M.baseTy Γ))
    (hc : (compilePureExpr M b).eval ρ = true → AllGameQueries P ((compilePureComp M c).eval ρ))
    (hd : (compilePureExpr M b).eval ρ = false → AllGameQueries P ((compilePureComp M d).eval ρ)) :
    AllGameQueries P ((compilePureComp M (.ite b c d)).eval ρ) := by
  dsimp only [compilePureComp, Comp.eval]
  cases h : (compilePureExpr M b).eval ρ
  · exact hd h
  · exact hc h

private theorem allGameQueries_cpc_caseSum {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {u v t : Ty S₀}
    {P : G.Domain → Prop} (e : Expr O₀ Γ (.sum u v))
    (l : Comp O₀ I₀ (u :: Γ) t) (r : Comp O₀ I₀ (v :: Γ) t)
    (ρ : Env (mapPureCtx M.baseTy Γ))
    (hl : ∀ x, (compilePureExpr M e).eval ρ = Sum.inl x →
      AllGameQueries P ((compilePureComp M l).eval (.cons x ρ)))
    (hr : ∀ y, (compilePureExpr M e).eval ρ = Sum.inr y →
      AllGameQueries P ((compilePureComp M r).eval (.cons y ρ))) :
    AllGameQueries P ((compilePureComp M (.caseSum e l r)).eval ρ) := by
  dsimp only [compilePureComp, Comp.eval]
  cases h : (compilePureExpr M e).eval ρ
  · exact hl _ h
  · exact hr _ h

private theorem allGameQueries_cpc_query {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)}
    {P : G.Domain → Prop} (g : I₀.Tag) (e : Expr O₀ Γ (I₀.dom g))
    (ρ : Env (mapPureCtx M.baseTy Γ))
    (hq : AllGameQueries P ((M.queryMacro g).eval (.cons ((compilePureExpr M e).eval ρ) .nil))) :
    AllGameQueries P ((compilePureComp M (.query g e)).eval ρ) := by
  dsimp only [compilePureComp, Comp.eval]
  rw [pure_bind, compWkTop1_eval]
  exact hq

private theorem allGameQueries_true {κ α : Type} {G : OracleSpec κ}
    (oa : OracleComp (unifSpec + G) α) : AllGameQueries (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind qy _ ih => rcases qy with _ | _ <;> [exact ih; exact ⟨trivial, ih⟩]

theorem allGameQueries_eval_of_zero {S : Sig} {O : Ops S} {κ₁ κ₂ : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂}
    {I : Iface S (unifSpec + G₂)} {Cd : GameCodec S G₁} {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G₁ Cd rIn aIn aOut out}
    {P₂ : G₂.Domain → Prop}
    {A : aIn.denote → OracleComp (unifSpec + G₁) aOut.denote} {x : rIn.denote}
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    (hi : R.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hh : R.handle.queries (fun _ => 1) (fun _ => 0) = 0)
    (hf : R.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    AllGameQueries P₂ (R.eval A x) :=
  allGameQueries_eval_of_handle R hfwd
    (allGameQueries_comp_of_queries_zero hfwd P₂ _ hi)
    (fun _ _ _ => allGameQueries_comp_of_queries_zero hfwd P₂ _ hh _)
    (allGameQueries_comp_of_queries_zero hfwd P₂ _ hf) A x (fun a => allGameQueries_true (A a))

end AllGameQueriesCombinators

/-! ## 4. Discharging 3 `FsPres` `.nat`-leaf obligations (`pubRed`, `slotSaltRed`, `slotWireRed`) -/

section FsProofs

variable {Pt : Type} [DecidableEq Pt] {ℓ w : ℕ}

omit [DecidableEq Pt] in
theorem sampleIdealComp_queries_zero {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T} (C : Crypto) (encT : Pt → PublicKey)
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : ReductionDsl.AtomicBaseUnif),
      Comp (ReductionDsl.atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hsampU : ∀ {Γ} (b : ReductionDsl.AtomicBaseUnif),
      (sampU (Γ := Γ) b).queries (fun _ => 1) (fun _ => 0) = 0) :
    (sampleIdealComp ℓ Pt C encT sampU).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [sampleIdealComp, sampleU64Comp, Comp.queries, hsampU]

private theorem slotSwMacroBundle_samp_queries_zero (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (s) :
    (((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).queries
      (fun _ => 1) (fun _ => 0)) = 0 := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · exact sampleIdealComp_queries_zero C encT
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit) (fun _ => rfl)
  · rfl
  · rfl
  · simp [slotSwMacroBundle, sampleMsgKeyComp, Comp.queries]
  · rfl

/-- `pubRed` on `fsCostedRedsInst` preserves `natFieldsFit w` unconditionally. -/
theorem fsPubRed_pres_natFit (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR : ℕ) (X : FsAdv Pt ℓ)
    (hX : AllGameQueries (G := FsG Pt ℓ)
      (natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := FsPubG Pt ℓ)
      (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc)
      (((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).pubRed).eval (fun _ => X) ()) := by
  dsimp only [fsCostedRedsInst]
  split_ifs with hℓ
  · rw [fsPubRedAtomic_eval_eq C ℓ encT X]
    unfold pubToAD pubRed; rw [StateT.run'_eq]
    refine allGameQueries_map Prod.fst
      (allGameQueries_simulateQ_state
        (pubRedImpl (fun c : ℕ × LCt => lPubOf protoSignalCodec c.2))
        (fun n s => by
          dsimp only [pubRedImpl]; simp only [StateT.run_lift]
          exact allGameQueries_bind (allGameQueries_coin n) fun _ => trivial)
        (fun t s ht => ?_) hX false)
    rcases t with (((((⟨h, p, m⟩ | ⟨h, ⟨p0, m0⟩, ⟨p1, m1⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨h, c⟩) | ⟨h, c⟩) <;>
      dsimp only [pubRedImpl]
    · simp only [StateT.run_lift]
      exact allGameQueries_bind (allGameQueries_query_inr _
        ((natFieldsFit_fsaeadRatchet_tr (h, p) m).mpr ((natFieldsFit_fsaeadPub_tr h (p, m)).mp ht))) fun _ => trivial
    · simp only [StateT.run_lift]
      exact allGameQueries_bind (allGameQueries_query_inr _
        ((natFieldsFit_fsaeadRatchet_ch (h, p0) m0 m1).mpr ((natFieldsFit_fsaeadPub_ch h (p0, m0) (p1, m1)).mp ht))) fun _ => trivial
    · simp only [StateT.run_lift]
      exact allGameQueries_bind (allGameQueries_query_inr _ natFieldsFit_fsaeadRatchet_cs) fun _ => trivial
    · simp only [StateT.run_bind, StateT.run_lift]
      exact allGameQueries_bind (allGameQueries_query_inr _ natFieldsFit_fsaeadRatchet_cr) fun rc => by
        cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
    · obtain ⟨hh, hc⟩ := (natFieldsFit_fsaeadPub_dl h c).mp ht
      cases lPubOf protoSignalCodec c.2 with
      | none => simp [AllGameQueries]
      | some p =>
        simp only [StateT.run_lift]
        exact allGameQueries_bind (allGameQueries_map _
          (allGameQueries_query_inr _ ((natFieldsFit_fsaeadRatchet_dl (h, p) c).mpr ⟨hh, hc⟩))) fun _ => trivial
    · obtain ⟨hh, hc⟩ := (natFieldsFit_fsaeadPub_ij h c).mp ht
      cases lPubOf protoSignalCodec c.2 with
      | none => simp [AllGameQueries, StateT.run_get]
      | some p =>
        simp only [StateT.run_lift]
        exact allGameQueries_bind (allGameQueries_map _
          (allGameQueries_query_inr _ ((natFieldsFit_fsaeadRatchet_ij (h, p) c).mpr ⟨hh, hc⟩))) fun _ => trivial
  · exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl

private theorem allGameQueries_slotRedHandle (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (k : ℕ)
    {slTy srTy : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)}
    (encL : ∀ {Γ}, Comp (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
      (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ}, Comp (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
      (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, Comp (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
      (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ}, Comp (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
      (.prod (.opt (.base .plain)) srTy))
    (hencL : ∀ {Γ}, (encL (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = 0)
    (hdecL : ∀ {Γ}, (decL (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = 0)
    (hencR : ∀ {Γ}, (encR (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = 0)
    (hdecR : ∀ {Γ}, (decR (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = 0)
    (s : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) (.prod (.tbl slTy) (.tbl srTy))).denote)
    (t : (SlotG Pt ℓ).Domain)
    (ht : natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) :
    AllGameQueries (G := SlotG Pt ℓ)
      (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc)
      ((compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)).eval
        (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) := by
  let M := slotSwMacroBundle (Pt := Pt) C ℓ encT idOf
  have hsmp := slotSwMacroBundle_samp_queries_zero (Pt := Pt) (ℓ := ℓ) C encT idOf
  have hzero : ∀ {Γ u v t'} (e : Expr _ Γ u) (c : Comp _ _ (u :: Γ) v) (ρ),
      c.queries (fun _ => 1) (fun _ => 0) = 0 →
      (k' : Comp _ _ (v :: u :: Γ) t') → k'.queries (fun _ => 1) (fun _ => 0) = 0 →
      AllGameQueries (G := SlotG Pt ℓ) (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc)
        ((compilePureComp M (.bind (.ret e) (.bind c k'))).eval ρ) := fun e c ρ hc k' hk' =>
    allGameQueries_cpc_callC M _ _ _ (allGameQueries_cpc_bind M _ _ _
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ (queries_compilePureComp_eq_zero M hsmp c hc) _)
      (fun _ => allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ (queries_compilePureComp_eq_zero M hsmp k' hk') _))
  dsimp only [slotRedHandleC]
  refine allGameQueries_cpc_caseSum M _ _ _ _ (fun am ham => ?_) (fun ac hac => ?_)
  · rcases t with ⟨a, m⟩ | ⟨a, c⟩ <;>
      dsimp only [M, slotSwMacroBundle, compilePureExpr, mapPureVar, Expr.eval, Env.get, Expr.v1, slotOtccaCodec] at ham <;>
      cases ham
    obtain ⟨ha1, ha2⟩ := (natFieldsFit_slotOtcca_enc a m).mp ht
    dsimp only [slotRedEncC, querySlotEncC]
    refine allGameQueries_cpc_ite M _ _ _ _ (fun _ => allGameQueries_cpc_bind M _ _ _
      (allGameQueries_cpc_query M _ _ _ ?_) (fun _ => allGameQueries_cpc_ret M _ _))
      (fun _ => allGameQueries_cpc_ite M _ _ _ _ (fun _ => hzero _ _ _ hencR _ rfl) (fun _ => hzero _ _ _ hencL _ rfl))
    dsimp only [M, slotSwMacroBundle, compilePureExpr, mapPureVar, Comp.eval, Expr.eval, Env.get, Expr.v0, slotOtccaTargetIface]
    exact allGameQueries_map_query_inr _ _ ((natFieldsFit_slotOtcca_enc (slotAdOfV (slotAdV a)) m).mpr ⟨ha1, ha2⟩)
  · rcases t with ⟨a, m⟩ | ⟨a, c⟩ <;>
      dsimp only [M, slotSwMacroBundle, compilePureExpr, mapPureVar, Expr.eval, Env.get, Expr.v1, slotOtccaCodec] at hac <;>
      cases hac
    obtain ⟨ha1, ha2⟩ := (natFieldsFit_slotOtcca_dec a c).mp ht
    dsimp only [slotRedDecC, querySlotDecC]
    refine allGameQueries_cpc_ite M _ _ _ _ (fun _ => allGameQueries_cpc_bind M _ _ _
      (allGameQueries_cpc_query M _ _ _ ?_) (fun _ => allGameQueries_cpc_ret M _ _))
      (fun _ => allGameQueries_cpc_ite M _ _ _ _ (fun _ => hzero _ _ _ hdecR _ rfl) (fun _ => hzero _ _ _ hdecL _ rfl))
    dsimp only [M, slotSwMacroBundle, compilePureExpr, mapPureVar, Comp.eval, Expr.eval, Env.get, Expr.v0, slotOtccaTargetIface]
    exact allGameQueries_map_query_inr _ _ ((natFieldsFit_slotOtcca_dec (slotAdOfV (slotAdV a)) _).mpr ⟨ha1, ha2⟩)

/-- `slotSaltRed` on `fsCostedRedsInst` preserves `natFieldsFit w` unconditionally. -/
theorem fsSlotSaltRed_pres_natFit (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR m : ℕ) (X : SlotAdv Pt ℓ)
    (hX : AllGameQueries (G := SlotG Pt ℓ)
      (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := SlotG Pt ℓ)
      (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc)
      (((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).slotSaltRed m).eval (fun _ => X) ()) := by
  dsimp only [fsCostedRedsInst]
  split_ifs
  · have hsmp := slotSwMacroBundle_samp_queries_zero (Pt := Pt) (ℓ := ℓ) C encT idOf
    exact allGameQueries_eval_of_handle (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m) (fun _ => rfl)
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _
        (queries_compilePureComp_eq_zero _ hsmp _ (by simp [slotSaltRedProg, slotSaltInitC, sampleSlotSeedC, Comp.queries])))
      (fun s t ht => allGameQueries_slotRedHandle C encT idOf (m / 2) _ _ _ _
        (by simp [otImplEncC, sampleSlotIdealC, Comp.queries]) (by simp [otImplDecC, Comp.queries])
        (by simp [slotSaltEncC, slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, Comp.queries])
        (by dsimp only [slotSaltDecC]; simp [slotKeyOfC, sampleSlotMsgKeyC, Comp.queries]) s t ht)
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ (queries_compilePureComp_eq_zero _ hsmp _ rfl))
      (fun _ => X) () (fun _ => hX)
  · exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl

/-- `slotWireRed` on `fsCostedRedsInst` preserves `natFieldsFit w` unconditionally. -/
theorem fsSlotWireRed_pres_natFit (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR m : ℕ) (X : SlotAdv Pt ℓ)
    (hX : AllGameQueries (G := SlotG Pt ℓ)
      (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := SlotG Pt ℓ)
      (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc)
      (((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).slotWireRed m).eval (fun _ => X) ()) := by
  dsimp only [fsCostedRedsInst]
  split_ifs
  · have hsmp := slotSwMacroBundle_samp_queries_zero (Pt := Pt) (ℓ := ℓ) C encT idOf
    exact allGameQueries_eval_of_handle (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR m) (fun _ => rfl)
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ (queries_compilePureComp_eq_zero _ hsmp _ rfl))
      (fun s t ht => allGameQueries_slotRedHandle C encT idOf (m / 2) _ _ _ _
        (by simp [slotSaltEncC, slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, Comp.queries])
        (by dsimp only [slotSaltDecC]; simp [slotKeyOfC, sampleSlotMsgKeyC, Comp.queries])
        (by simp [slotSaltEncC, slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, Comp.queries])
        (by dsimp only [slotSaltDecC]; simp [slotKeyOfC, sampleSlotMsgKeyC, Comp.queries]) s t ht)
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ (queries_compilePureComp_eq_zero _ hsmp _ rfl))
      (fun _ => X) () (fun _ => hX)
  · exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl

end FsProofs

/-! ## 5. Discharging all 3 SM self-reductions (`challSim`, `privRedB`, `challSimDF`) -/

section SmSelfProofs

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w : ℕ}

omit [Zero Pt] [SampleableType Pt] in
private theorem allGameQueries_thm1_challSim (Δ qep : ℕ) (X : Fig8Adv Pt ℓ)
    (hX : AllGameQueries (G := Fig8G Pt ℓ)
      (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := Fig8G Pt ℓ)
      (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc)
      (challSim Δ qep X) := by
  unfold challSim CryptoGames.SM.Thm1.simRun; simp only [bind_assoc]
  refine allGameQueries_bind (allGameQueries_probComp_liftM _ ($ᵗ Bool)) fun b => ?_
  rw [StateT.run'_eq, bind_map_left]
  refine allGameQueries_bind (allGameQueries_simulateQ_state
    (CryptoGames.SM.Thm1.simImpl Δ qep (fun _ => none) none)
    (fun n s => by
      simp only [CryptoGames.SM.Thm1.simImpl, QueryImpl.add_apply_inl, CryptoGames.SM.Thm1.simCoins, StateT.run_lift]
      exact allGameQueries_bind (allGameQueries_coin n) fun _ => trivial)
    (fun t s ht => ?_) hX ({ st := fun _ => (), b } : Mirror _ _)) fun _ => trivial
  rcases t with ((((⟨P, m, r⟩ | ⟨P, m0, m1, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, CryptoGames.SM.Thm1.simTransmit, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_query_inr _ (natFieldsFit_fig8Sm_tr P m r)) fun rc => by
      rcases rc.1 with _ | c' <;> cases s.epMgmt Δ qep P r.isSome <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, CryptoGames.SM.Thm1.simChall, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.epMgmt Δ qep P r.isSome with
    | none => simp [AllGameQueries]
    | some _ =>
      simp only []; split
      · simp [AllGameQueries]
      · simp only [CryptoGames.SM.Thm1.simSend, StateT.run_bind, StateT.run_lift]
        exact allGameQueries_bind (allGameQueries_query_inr _ (natFieldsFit_fig8Sm_tr P _ r)) fun rc => by
          cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, CryptoGames.SM.Thm1.simDeliver, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_query_inr _ ht) fun rc => by
      rcases rc.1 with _ | (_ | ⟨t', i', m⟩) <;> cases s.inTransit P.other c <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, CryptoGames.SM.Thm1.simInject, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_query_inr _ ht) fun rc => by
      rcases rc.1 with _ | (_ | _) <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, QueryImpl.add_apply_inr,
      CryptoGames.SM.Thm1.simCorr, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_query_inr _ (natFieldsFit_fig8Sm_cr P)) fun rc => by
      cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]

omit [Zero Pt] [SampleableType Pt] in
private theorem allGameQueries_thmB_privRedB (Δ qep i : ℕ)
    (blank : LibsignalMsgPublicPart × Plain ℓ → LibsignalMsgPublicPart × Plain ℓ)
    (X : Fig8Adv Pt ℓ)
    (hX : AllGameQueries (G := Fig8G Pt ℓ)
      (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := Fig8G Pt ℓ)
      (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc)
      (privRedB Δ qep i blank X) := by
  unfold privRedB CryptoGames.SM.ThmB.simRun; simp only [bind_assoc]
  refine allGameQueries_bind (allGameQueries_probComp_liftM _ ($ᵗ Bool)) fun b => ?_
  rw [StateT.run'_eq, bind_map_left]
  refine allGameQueries_bind (allGameQueries_simulateQ_state
    (CryptoGames.SM.ThmB.simImpl Δ qep (fun t => if t < i then some blank else none) (some (i, blank)))
    (fun n s => by
      simp only [CryptoGames.SM.ThmB.simImpl, QueryImpl.add_apply_inl, CryptoGames.SM.ThmB.simCoins, StateT.run_lift]
      exact allGameQueries_bind (allGameQueries_coin n) fun _ => trivial)
    (fun t s ht => ?_) hX ({ st := fun _ => (), b } : Mirror _ _)) fun _ => trivial
  rcases t with ((((⟨P, m, r⟩ | ⟨P, m0, m1, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, CryptoGames.SM.ThmB.simTransmit, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_query_inr _ (natFieldsFit_fig8Sm_tr P m r)) fun rc => by
      rcases rc.1 with _ | c' <;> cases s.epMgmt Δ qep P r.isSome <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, CryptoGames.SM.ThmB.simChall, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.epMgmt Δ qep P r.isSome with
    | none => simp [AllGameQueries]
    | some _ =>
      simp only []; split
      · simp [AllGameQueries]
      · simp only [CryptoGames.SM.ThmB.simSend]
        split <;> simp only [StateT.run_bind, StateT.run_lift]
        · exact allGameQueries_bind (allGameQueries_query_inr _ (natFieldsFit_fig8Sm_ch P _ _ r)) fun rc => by
            cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
        · exact allGameQueries_bind (allGameQueries_query_inr _ (natFieldsFit_fig8Sm_tr P _ r)) fun rc => by
            cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, CryptoGames.SM.ThmB.simDeliver, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_query_inr _ ht) fun rc => by
      rcases rc.1 with _ | (_ | ⟨t', i', m⟩) <;> cases s.inTransit P.other c <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, CryptoGames.SM.ThmB.simInject, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_query_inr _ ht) fun rc => by
      rcases rc.1 with _ | (_ | _) <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, QueryImpl.add_apply_inr,
      CryptoGames.SM.ThmB.simCorr, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_query_inr _ (natFieldsFit_fig8Sm_cr P)) fun rc => by
      cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]

omit [Zero Pt] [SampleableType Pt] in
private theorem allGameQueries_challSimDF'Paper (Δ qep : ℕ) (X : Fig8AdvDF Pt ℓ)
    (hX : AllGameQueries (G := Fig8DFG Pt ℓ)
      (natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc) X) :
    AllGameQueries (G := Fig8DFG Pt ℓ)
      (natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc)
      (challSimDF'Paper Δ qep X) := by
  unfold challSimDF'Paper
  refine allGameQueries_bind (allGameQueries_probComp_liftM _ ($ᵗ Bool)) fun b => ?_
  rw [StateT.run'_eq]
  refine allGameQueries_map Prod.fst (allGameQueries_simulateQ_state (simImplDF'Paper Δ qep)
    (fun n s => by
      simp only [simImplDF'Paper, QueryImpl.add_apply_inl, simCoinsDF, StateT.run_lift]
      exact allGameQueries_bind (allGameQueries_coin n) fun _ => trivial)
    (fun t s ht => ?_) hX ({ st := fun _ => (), b } : Mirror _ _))
  rcases t with (((((⟨P, m, _r⟩ | ⟨P, m0, m1, _r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c1, c2⟩)
  · simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      simTransmitDF'Paper, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_query_inr _ (natFieldsFit_fig8SmDF_tr P m none)) fun rc => by
      rcases rc.1 with _ | c' <;> cases s.epMgmt Δ qep P false <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      simChallDF'Paper, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.epMgmt Δ qep P false with
    | none => simp [AllGameQueries]
    | some _ =>
      simp only []; split
      · simp [AllGameQueries]
      · simp only [StateT.run_bind, StateT.run_lift]
        exact allGameQueries_bind (allGameQueries_query_inr _ (natFieldsFit_fig8SmDF_tr P _ none)) fun rc => by
          cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      simDeliverDF, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_query_inr _ ht) fun rc => by
      rcases rc.1 with _ | (_ | ⟨t', i', m⟩) <;> cases s.inTransit P.other c <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      simInjectDF, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_query_inr _ ht) fun rc => by
      rcases rc.1 with _ | (_ | _) <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      simCorrDFPaper, StateT.run_bind, StateT.run_get, pure_bind]
    split
    · simp [AllGameQueries]
    · simp only [StateT.run_bind, StateT.run_lift]
      exact allGameQueries_bind (allGameQueries_query_inr _ (natFieldsFit_fig8SmDF_cr P)) fun rc => by
        cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr,
      simDeliverForgeDF, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_query_inr _ ht) fun rc => by
      rcases rc.1 with _ | (_ | _) <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]

private theorem fig8RedsInst_challSim_pres_natFit (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (qep q : ℕ) (X : Fig8Adv Pt ℓ) (hqX : MakesAtMostQueries X q)
    (hX : AllGameQueries (G := Fig8G Pt ℓ)
      (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := Fig8G Pt ℓ)
      (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc)
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep q).challSim.eval
        (fun _ => X) ()) := by
  by_cases hℓ : ℓ < 10 ^ 6
  · rw [fig8RedsInst_challSim_eval Dh encPt C protoSignalCodec ℓ hℓ encT idOf lam qep q X hqX]
    exact allGameQueries_thm1_challSim (2 + 1) qep X hX
  · dsimp only [fig8RedsInst, compileSmAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
    exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl

private theorem fig8RedsInst_privRedB_pres_natFit (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (qep q i : ℕ) (X : Fig8Adv Pt ℓ) (hqX : MakesAtMostQueries X q)
    (hX : AllGameQueries (G := Fig8G Pt ℓ)
      (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := Fig8G Pt ℓ)
      (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc)
      (((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep q).privRedB i).eval
        (fun _ => X) ()) := by
  by_cases hℓ : ℓ < 10 ^ 6
  · rw [fig8RedsInst_privRedB_eval Dh encPt C protoSignalCodec ℓ hℓ encT idOf lam qep q i X hqX]
    exact allGameQueries_thmB_privRedB (2 + 1) qep i (lBlank ℓ) X hX
  · dsimp only [fig8RedsInst, compileSmAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
    exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl

/-- `fig8.challSim` on `v1SessionRedsHaltedClamped` preserves `natFieldsFit w` unconditionally on
`q`-query `Fig8Adv` inputs. -/
theorem fig8ChallSim_pres_natFit (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (X : Fig8Adv Pt ℓ)
    (hqX : MakesAtMostQueries X q)
    (hX : AllGameQueries (G := Fig8G Pt ℓ)
      (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := Fig8G Pt ℓ)
      (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc)
      ((dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q)).fig8.challSim X) := by
  dsimp only [dslMaps, DslMaps.fig8DslMaps]; rw [v1SessionRedsHaltedClamped_eq]
  by_cases hqep : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hqep, v1SessionRedsHaltedRaw_fig8]
    exact fig8RedsInst_challSim_pres_natFit Dh encPt C encT (idsOf idA idB) lam (qep + 1) q X hqX hX
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hqep)]
    simp only [SessionCostedHalt.clampSessionCostedReductions_fig8_challSim, v1SessionRedsHaltedRaw_fig8]
    exact fig8RedsInst_challSim_pres_natFit Dh encPt C encT (idsOf idA idB) lam ((q + 4) + 1) q X hqX hX

/-- `fig8.privRedB i` on `v1SessionRedsHaltedClamped` preserves `natFieldsFit w` unconditionally on
`q`-query `Fig8Adv` inputs. -/
theorem fig8PrivRedB_pres_natFit (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) (X : Fig8Adv Pt ℓ)
    (hqX : MakesAtMostQueries X q)
    (hX : AllGameQueries (G := Fig8G Pt ℓ)
      (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := Fig8G Pt ℓ)
      (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc)
      ((dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q)).fig8.privRedB i X) := by
  dsimp only [dslMaps, DslMaps.fig8DslMaps]; rw [v1SessionRedsHaltedClamped_eq]
  by_cases hqep : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hqep, v1SessionRedsHaltedRaw_fig8]
    exact fig8RedsInst_privRedB_pres_natFit Dh encPt C encT (idsOf idA idB) lam (qep + 1) q i X hqX hX
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hqep)]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    split_ifs
    · rw [v1SessionRedsHaltedRaw_fig8]
      exact fig8RedsInst_privRedB_pres_natFit Dh encPt C encT (idsOf idA idB) lam ((q + 4) + 1) q i X hqX hX
    · dsimp only [dummyFig8CostedReds]
      exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl

private theorem raw_challSimDF_pres_natFit (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep0 q : ℕ) (X : Fig8AdvDF Pt ℓ)
    (hqX : X.IsQueryBoundP (· matches Sum.inr _) q)
    (hX : AllGameQueries (G := Fig8DFG Pt ℓ)
      (natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc) X) :
    AllGameQueries (G := Fig8DFG Pt ℓ)
      (natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc)
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep0 q).challSimDF.eval (fun _ => X) ()) := by
  rw [v1SessionRedsHaltedRaw_eq]; dsimp only []
  by_cases hℓ : ℓ < 10 ^ 6
  · have hqX' : CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF X q := by
      unfold CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF
      convert hqX; rename_i qx; cases qx <;> rfl
    rw [v1SessionRedsPaper_challSimDF_eval ℓ hℓ C K idA idB Dh encPt encT decT lam qep0 q X hqX']
    exact allGameQueries_challSimDF'Paper (2 + 1) (qep0 + 1) X hX
  · dsimp only [CryptoVerification.E2E.v1SessionRedsPaper, challSimDF'PaperAtomicProg, compileSmDFAtomic, guardRed]
    simp only [hℓ, ↓reduceIte]
    exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl

/-- `challSimDF` on `v1SessionRedsHaltedClamped` preserves `natFieldsFit w` unconditionally on
`q`-query `Fig8AdvDF` inputs. -/
theorem outerChallSimDF_pres_natFit (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (X : Fig8AdvDF Pt ℓ)
    (hqX : X.IsQueryBoundP (· matches Sum.inr _) q)
    (hX : AllGameQueries (G := Fig8DFG Pt ℓ)
      (natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc) X) :
    AllGameQueries (G := Fig8DFG Pt ℓ)
      (natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc)
      ((dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q)).challSimDF X) := by
  dsimp only [dslMaps]
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hqep : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hqep]
    exact raw_challSimDF_pres_natFit C K idA idB Dh encPt encT decT lam qep q X hqX hX
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam
      (Nat.lt_of_not_ge hqep)]
    simp only [SessionCostedHalt.clampSessionCostedReductions_challSimDF]
    exact raw_challSimDF_pres_natFit C K idA idB Dh encPt encT decT lam (q + 4) q X hqX hX

end SmSelfProofs

end Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
