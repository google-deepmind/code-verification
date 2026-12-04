/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.Glue.GameEquivBase  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG

/-!
# Shared Compilation Primitives, Budget Monotonicity, and Impossibility Lemma for HNDL (`CompileBase`)

Untrusted, proof-side only (`std3` axioms only). Provides shared compilation infrastructure for
`CtCollNat`, `CompileKemCca`, and `CompileHkdfPrf`:

1. **`LawfulBitCodec` instances (§1):**
   `lawful_kemCcaQuery`, `lawful_hkdfPrfQuery`, `lawful_primKemCca_domain`,
   `lawful_primHkdfPrf_domain`.
2. **Width-configured canonical wire sections & closed `RedGenOK1` (§2):**
   `pqKemCcaWireSecW`, `pqKemCcaW_bridgeCompat`, `CanonKemCcaTag`, `pqKemCca_redGenOK1`,
   `pqHkdfPrfWireSecW`, `pqHkdfPrfW_bridgeCompat`, `CanonHkdfPrfTag`, `pqHkdfPrf_redGenOK1`,
   plus native macro-free `ExtCodeC` bundles `pqECNatKemCca` and `pqECNatHkdfPrf`.
3. **Budget monotonicity for `TargetRAMWithin`, `KemIndCcaNativeRAMWithin`, &
   `HkdfPrfNativeRAMWithin` (§3):**
   Self-contained proof (zero Session imports) that halting runs are invariant under larger `(T, Q, D)`.
4. **Impossibility lemma for raw `hndlCtCollSpecAdv` (§4):**
   `not_kemIndCcaNativeRAMWithin_hndlCtCollSpecAdv` proves that for every word width `w ≤ 255`
   (including the entire `RAMWordWindow w` range `64 ≤ w ≤ 192`), `hndlCtCollSpecAdv` cannot satisfy
   `KemIndCcaNativeRAMWithin w T D`, because its very first coin draw is `unifSpec` query
   `2 ^ 256 - 1 ≥ 2 ^ w`, whereas every `w`-bit native `OracleWordRAM` `.rand` instruction queries
   a register value `< 2 ^ w`. This documents why `CtCollNat` compiles an `evalDist`-equivalent
   native adversary using `w`-bit `atomicSampCodeR` draws.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMData RAMInstr RAMMacros
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot TargetRAMWithin ansBudgetSum eqOnAnsAt evalOracleRAM
  packBits ramInstrPreCost ramLoad ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep
  ramStepWithin restrictAnsAt routeUnifAssoc supportAnsAt wordsFor)
open _root_.MainSecurity.RAMBound (unifAssocBridge)
open _root_.ReductionDsl (CostedReduction GameCodec Iface Ty pqAtomicOps pqAtomicSig
  drKeyOfV drKeyV)
open _root_.SignalPqxdh (Bytes PrimBaseSpec PrimQuery Primitives primSpec)
open _root_.SignalPqxdh.NativeCodecs (enc dec)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget ramWireMin)
open _root_.SignalPqxdh.Hndl (HkdfPrfAdv HkdfPrfNativeRAMWithin HkdfPrfQuery KemCcaQuery
  KemIndCcaAdv KemIndCcaNativeRAMWithin hkdfPrfAnsBudget hkdfPrfSpec instBitCodecHkdfPrfQuery
  instBitCodecHkdfPrfSigma instBitCodecKemCcaQuery instBitCodecKemCcaSigma kemCcaAnsBudget
  kemCcaSpec)
open Computational.Proofs.Hndl.Glue.GameEquivBase (hndlCtCollSpecAdv kemCcaAdvPqxdhToSpec)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (ctCollAdv embedUnifTo)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (bv256ToVec32 hkdfPrfOracle pqHkdfPrfAnsBridge
  pqHkdfPrfIface pqHkdfPrfQuerySer pqKemCcaAnsBridge pqKemCcaIface pqKemCcaQuerySer vec32ToBv256
  vec32ToBv256_bv256ToVec32)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_nat lawfulBitCodec_sum
  lawfulBitCodec_uint8 lawfulBitCodec_vector)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn gen_of_asmOn_ops)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_extOKOn_opB pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (dec_enc lawful_bytes lawful_primQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag CanonWidths ansBridgeReSamp
  authPTagOfPrimW authPTagOfPrimW_enc authPTag_enc_ofPrimW
  pqQuerySer_queryCodeOKOn querySerReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagAnsFwd authPTag_ansFwd_dec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits packBits_mem_lt
  ramDataFits_empty ramDataFits_ramLoad)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ)

/-! ## §1. `LawfulBitCodec` Instances for `KemCcaQuery` and `HkdfPrfQuery` -/

theorem lawful_kemCcaQuery : LawfulBitCodec KemCcaQuery := by
  intro q rest
  cases q with
  | decaps ct =>
      change (BitCodec.decode (BitCodec.encode ct ++ rest)).map
        (fun p => (KemCcaQuery.decaps p.1, p.2)) = some (.decaps ct, rest)
      rw [dec_enc lawful_bytes]
      rfl

theorem lawful_hkdfPrfQuery : LawfulBitCodec HkdfPrfQuery := by
  have hV : LawfulBitCodec (List.Vector UInt8 32) := lawfulBitCodec_vector 32 lawfulBitCodec_uint8
  intro q rest
  cases q with
  | eval3 d1 d2 d3 =>
      change (do
        let (t, r) ← BitCodec.decode (α := Nat)
          (BitCodec.encode (0 : Nat) ++ BitCodec.encode d1 ++ BitCodec.encode d2 ++
            BitCodec.encode d3 ++ rest)
        match t with
        | 0 => do
            let (a1, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            let (a2, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            let (a3, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            some (HkdfPrfQuery.eval3 a1 a2 a3, r)
        | 1 => do
            let (a1, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            let (a2, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            let (a3, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            let (a4, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            some (HkdfPrfQuery.eval4 a1 a2 a3 a4, r)
        | _ => none) = some (HkdfPrfQuery.eval3 d1 d2 d3, rest)
      simp only [List.append_assoc]
      rw [dec_enc lawfulBitCodec_nat]
      dsimp only [Bind.bind, Option.bind]
      rw [dec_enc hV]
      dsimp only [Bind.bind, Option.bind]
      rw [dec_enc hV]
      dsimp only [Bind.bind, Option.bind]
      rw [dec_enc hV]
      rfl
  | eval4 d1 d2 d3 d4 =>
      change (do
        let (t, r) ← BitCodec.decode (α := Nat)
          (BitCodec.encode (1 : Nat) ++ BitCodec.encode d1 ++ BitCodec.encode d2 ++
            BitCodec.encode d3 ++ BitCodec.encode d4 ++ rest)
        match t with
        | 0 => do
            let (a1, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            let (a2, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            let (a3, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            some (HkdfPrfQuery.eval3 a1 a2 a3, r)
        | 1 => do
            let (a1, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            let (a2, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            let (a3, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            let (a4, r) ← BitCodec.decode (α := List.Vector UInt8 32) r
            some (HkdfPrfQuery.eval4 a1 a2 a3 a4, r)
        | _ => none) = some (HkdfPrfQuery.eval4 d1 d2 d3 d4, rest)
      simp only [List.append_assoc]
      rw [dec_enc lawfulBitCodec_nat]
      dsimp only [Bind.bind, Option.bind]
      rw [dec_enc hV]
      dsimp only [Bind.bind, Option.bind]
      rw [dec_enc hV]
      dsimp only [Bind.bind, Option.bind]
      rw [dec_enc hV]
      dsimp only [Bind.bind, Option.bind]
      rw [dec_enc hV]
      rfl

theorem lawful_primKemCca_domain : LawfulBitCodec (primSpec + kemCcaSpec).Domain :=
  lawfulBitCodec_sum lawful_primQuery lawful_kemCcaQuery

theorem lawful_primHkdfPrf_domain : LawfulBitCodec (primSpec + hkdfPrfSpec).Domain :=
  lawfulBitCodec_sum lawful_primQuery lawful_hkdfPrfQuery

/-! ## §2. Width-Configured Wire Sections, Closed `RedGenOK1`, & Native `ExtCodeC` Bundles -/

/-- Width-configured `WireSec` for `pqKemCcaIface` ↔ `primSpec + kemCcaSpec`. -/
@[expose] def pqKemCcaWireSecW (W : CanonWidths) :
    WireSec (primSpec + kemCcaSpec) (PrimBaseSpec + kemCcaSpec) pqKemCcaIface where
  toQ
    | .inl t, x => .inl (t.enc x)
    | .inr (), ct => .inr (.decaps ct)
  ofQ
    | .inl q => ⟨.inl (authPTagOfPrimW W q).1, (authPTagOfPrimW W q).2⟩
    | .inr (.decaps ct) => ⟨.inr (), ct⟩
  toQ_ofQ
    | .inl q => congrArg Sum.inl (authPTag_enc_ofPrimW W q)
    | .inr (.decaps _) => rfl
  ansFwd
    | .inl t, x, y => authPTagAnsFwd t x y
    | .inr (), _, y => y
  ansBack
    | .inl t, x, a => t.dec x a
    | .inr (), _, a => a
  fwd_back
    | .inl t, x, a => authPTag_ansFwd_dec t x a
    | .inr (), _, _ => rfl

theorem pqKemCcaW_bridgeCompat (W : CanonWidths) :
    @BridgeCompatJ _ _ _ pqKemCcaIface (pqKemCcaWireSecW W).domCodec
      (pqKemCcaWireSecW W).pairCodec _ _ _ _ (pqKemCcaWireSecW W).wireIso
      (unifAssocBridge primSpec kemCcaSpec) :=
  (pqKemCcaWireSecW W).bridgeCompat (unifAssocBridge primSpec kemCcaSpec) (fun _ => rfl) <| by
    rintro (t | ⟨⟩) _ <;> rfl

/-- Canonical tag predicate on `pqKemCcaIface`. -/
@[expose] def CanonKemCcaTag (W : CanonWidths) : pqKemCcaIface.Tag → Prop
  | .inl t => CanonAuthPTag W t
  | .inr () => True

theorem pqKemCcaW_ofQ_toQ (W : CanonWidths) (g : pqKemCcaIface.Tag)
    (hg : CanonKemCcaTag W g) (x : (pqKemCcaIface.dom g).denote) :
    (pqKemCcaWireSecW W).ofQ ((pqKemCcaWireSecW W).toQ g x) = ⟨g, x⟩ := by
  rcases g with t | ⟨⟩
  · have h := authPTagOfPrimW_enc W t hg x
    change (⟨Sum.inl (authPTagOfPrimW W (t.enc x)).1, (authPTagOfPrimW W (t.enc x)).2⟩ :
      Σ g' : pqKemCcaIface.Tag, (pqKemCcaIface.dom g').denote) = ⟨.inl t, x⟩
    rw [h]
  · rfl

/-- Generalized tag-local `QueryCodeOKOn` allowing any global answer predicate `A` that agrees
with `B.nativeAnsA cap` on all tags in `U`. -/
theorem pqQuerySer_queryCodeOKOn_ans {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hLW : LawfulBitCodec W.Domain)
    {B : Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge I W} {w : Nat}
    (Sr : Computational.Proofs.WordRAM.Native.PqQuerySer.PqIfaceQuerySer B w) (ws : WireSec W T I)
    (htoQ : ∀ g x, ws.toQ g x = B.toQ g x)
    (hpair : ∀ g x y,
      BitCodec.encode (⟨ws.toQ g x, ws.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q))
    {O : ReductionDsl.Ops pqAtomicSig} {cap Bm : Nat} {M : RAMMacros}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred I}
    (hw : 0 < w) (hcap : Fits w cap) (U : I.Tag → Prop)
    (hAg : ∀ g, U g → ∀ x y, B.nativeAnsA cap g x y ↔ A g x y)
    (hRet : ∀ g, U g → ∀ x, ws.ofQ (ws.toQ g x) = ⟨g, x⟩) :
    letI := ws.domCodec
    letI := ws.pairCodec
    QueryCodeOKOn (O := O) w M sEnc A Bm U (Sr.nativeQueryCode hw cap) := by
  let _ := ws.domCodec
  let _ := ws.pairCodec
  intro g hg
  have hEncQ : ∀ x, BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) =
      BitCodec.encode (B.toQ g x) := fun x => by
    show BitCodec.encode (ws.toQ g x) = _
    rw [htoQ g x]
  have hSplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
            (Computational.Proofs.WordRAM.Compile.Interface.wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++
          Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc (B.codLay g') y := fun g' x y => by
    show BitCodec.encode (⟨ws.toQ g' x, ws.ansFwd g' x y⟩ : Σ q : W.Domain, W.Range q) =
      BitCodec.encode (ws.toQ g' x) ++
        Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc (B.codLay g') y
    rw [hpair g' x y, htoQ g' x]
    exact B.pair_encode_split g' x y
  have hOn := Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.queryPrimOKN_on_tag
    (O := O) (A := A) (A_g := B.nativeAnsA cap)
    (L := fun x => (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + cap)
    (Lsuf := fun _ => cap)
    (KeepD := (· = Computational.Proofs.WordRAM.Compile.Interface.regFp))
    (In := fun bs v => bs = Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc (B.codLay g) v ∧
      Fits w bs.length)
    hw g (fun _ => True) (hAg g hg) (Sr.serCode_length g)
    (Computational.Proofs.WordRAM.Compile.PqQueryCodes.pqLenGuardBlk_length cap)
    (B.desCode_length w hw g)
    Computational.Proofs.WordRAM.Native.SerI.serKeepN_regFp_regQ rfl
    (fun p o hb hblk => Sr.serFOK hw g M p o hb hblk)
    (fun _ _ x ⟨hws, hn⟩ => by rw [hEncQ x]; exact ⟨hws, hn⟩)
    (fun x _ => Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.decode_encode_of_retract
      hLW ws (hRet g hg x))
    (fun _ _ hblk => B.lenGuard_aGuardOK hSplit hcap hblk)
    (fun p o hb hblk => B.desFOKN_of_fits hw g M p o hb hblk)
    (fun x y hy =>
      ⟨Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc (B.codLay g) y,
        ⟨rfl, Computational.Proofs.WordRAM.Compile.Phase.fits_mono ((hAg g hg x y).mpr hy) hcap⟩,
        (hAg g hg x y).mpr hy, hSplit g x y⟩)
    (fun x y hy => by
      rw [hSplit g x y, List.length_append]
      exact Nat.add_le_add_left ((hAg g hg x y).mpr hy) _)
    (fun _ _ _ => le_rfl)
    (Computational.Proofs.WordRAM.Native.DesSlope.ndesSlopeTD_mono (B.codLay g) w)
  have hOn' := hOn.mono_time (fun x => by
    show 2 * Sr.serTime g x +
        ((BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + cap) + 4 +
        Computational.Proofs.WordRAM.Native.DesSlope.ndesSlopeTD (B.codLay g) w cap + 12 ≤
      Bm * I.qCost g + (Sr.nativeQueryCode hw cap).XQ g x
    rw [hEncQ x]
    exact Nat.le_add_left _ (Bm * I.qCost g))
  obtain ⟨hl, hΔ⟩ := hOn'
  refine ⟨hl, fun Δ => ?_⟩
  obtain ⟨time, hb, ok⟩ := hΔ Δ
  exact ⟨time, hb, fun p offs dst room o hr hblk ρ hb0 =>
    match ρ with
    | .cons x ρ' => ok p offs dst room o hr hblk x trivial ρ' hb0⟩

theorem pqKemCca_reSamp_queryCodeOKOn_ans (W : CanonWidths) (f : SampFn pqKemCcaIface)
    {O : ReductionDsl.Ops pqAtomicSig} {w cap Bm : Nat} {M : RAMMacros}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred (reSampI pqKemCcaIface f)}
    (U : (reSampI pqKemCcaIface f).Tag → Prop)
    (hUW : ∀ g, U g → CanonKemCcaTag W g)
    (hAg : ∀ g, U g → ∀ x y,
      (ansBridgeReSamp pqKemCcaAnsBridge f).nativeAnsA cap g x y ↔ A g x y)
    (hw : 0 < w) (hcap : Fits w cap) :
    letI := ((pqKemCcaWireSecW W).reSamp f).domCodec
    letI := ((pqKemCcaWireSecW W).reSamp f).pairCodec
    QueryCodeOKOn (O := O) w M sEnc A Bm U
      ((querySerReSamp (pqKemCcaQuerySer hw) f).nativeQueryCode hw cap) :=
  pqQuerySer_queryCodeOKOn_ans lawful_primKemCca_domain
    (querySerReSamp (pqKemCcaQuerySer hw) f) ((pqKemCcaWireSecW W).reSamp f)
    (fun g _ => by rcases g with _ | ⟨⟩ <;> rfl)
    (fun g _ _ => by rcases g with _ | ⟨⟩ <;> rfl)
    hw hcap U hAg (fun g hg x => pqKemCcaW_ofQ_toQ W g (hUW g hg) x)

/-- Closed macro-free `RedGenOK1` (`B = 35`, `RAMMacros.none`) on `reSampI pqKemCcaIface f`
with custom answer predicate `A` agreeing with `nativeAnsA cap` on `U ⊆ CanonKemCcaTag W`. -/
theorem pqKemCca_redGenOK1_ans {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (f : SampFn pqKemCcaIface) (w cap : Nat) (hw : 64 ≤ w) (hw' : w ≤ 192)
    (hI : (reSampI pqKemCcaIface f).smp = pqSampR w (by omega)) (hcap : Fits w cap)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred (reSampI pqKemCcaIface f))
    (U : (reSampI pqKemCcaIface f).Tag → Prop)
    (hUW : ∀ g, U g → CanonKemCcaTag W g)
    (hAg : ∀ g, U g → ∀ x y,
      (ansBridgeReSamp pqKemCcaAnsBridge f).nativeAnsA cap g x y ↔ A g x y)
    (R : CostedReduction pqAtomicOps (reSampI pqKemCcaIface f) G Cd rIn aIn aOut out)
    (hU : RedQueriesIn (I := reSampI pqKemCcaIface f) U R)
    (hO : redOpsB pqMFOpB R = true) :
    letI := ((pqKemCcaWireSecW W).reSamp f).domCodec
    letI := ((pqKemCcaWireSecW W).reSamp f).pairCodec
    RedGenOK1 35 w RAMMacros.none sEnc A (pqEMF w)
      (asmExtCodeC (atomicSampCodeR w (by omega) hI)
        ((querySerReSamp (pqKemCcaQuerySer (w := w) (by omega)) f).nativeQueryCode (by omega) cap)
        concreteCompMapCfmCode) R :=
  letI := ((pqKemCcaWireSecW W).reSamp f).domCodec
  letI := ((pqKemCcaWireSecW W).reSamp f).pairCodec
  gen_of_asmOn_ops (pqEMF w) (atomicSampCodeR w (by omega) hI) _ concreteCompMapCfmCode
    U R (pqEMF_extOKOn_opB w 35 hw (by omega) RAMMacros.none)
    (atomicSampCodeR_ok35' _ hw hI)
    (pqKemCca_reSamp_queryCodeOKOn_ans W f U hUW hAg (by omega) hcap)
    (concreteCompMapCfmCode_ok le_rfl) (redOps_of_redOpsB pqMFOpB R hO) hU (by omega) (by omega)

theorem pqKemCca_reSamp_queryCodeOKOn (W : CanonWidths) (f : SampFn pqKemCcaIface)
    {O : ReductionDsl.Ops pqAtomicSig} {w cap Bm : Nat} {M : RAMMacros}
    (hw : 0 < w) (hcap : Fits w cap) :
    letI := ((pqKemCcaWireSecW W).reSamp f).domCodec
    letI := ((pqKemCcaWireSecW W).reSamp f).pairCodec
    QueryCodeOKOn (O := O) w M sEnc ((ansBridgeReSamp pqKemCcaAnsBridge f).nativeAnsA cap) Bm
      (CanonKemCcaTag W)
      ((querySerReSamp (pqKemCcaQuerySer hw) f).nativeQueryCode hw cap) :=
  pqQuerySer_queryCodeOKOn lawful_primKemCca_domain
    (querySerReSamp (pqKemCcaQuerySer hw) f) ((pqKemCcaWireSecW W).reSamp f)
    (fun g _ => by rcases g with _ | ⟨⟩ <;> rfl)
    (fun g _ _ => by rcases g with _ | ⟨⟩ <;> rfl) hw hcap (CanonKemCcaTag W)
    (pqKemCcaW_ofQ_toQ W)

/-- Closed macro-free `RedGenOK1` (`B = 35`, `RAMMacros.none`) on `reSampI pqKemCcaIface f`. -/
theorem pqKemCca_redGenOK1 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (f : SampFn pqKemCcaIface) (w cap : Nat) (hw : 64 ≤ w) (hw' : w ≤ 192)
    (hI : (reSampI pqKemCcaIface f).smp = pqSampR w (by omega)) (hcap : Fits w cap)
    (R : CostedReduction pqAtomicOps (reSampI pqKemCcaIface f) G Cd rIn aIn aOut out)
    (hU : RedQueriesIn (I := reSampI pqKemCcaIface f) (CanonKemCcaTag W) R)
    (hO : redOpsB pqMFOpB R = true) :
    letI := ((pqKemCcaWireSecW W).reSamp f).domCodec
    letI := ((pqKemCcaWireSecW W).reSamp f).pairCodec
    RedGenOK1 35 w RAMMacros.none sEnc
      ((ansBridgeReSamp pqKemCcaAnsBridge f).nativeAnsA cap) (pqEMF w)
      (asmExtCodeC (atomicSampCodeR w (by omega) hI)
        ((querySerReSamp (pqKemCcaQuerySer (w := w) (by omega)) f).nativeQueryCode (by omega) cap)
        concreteCompMapCfmCode) R :=
  letI := ((pqKemCcaWireSecW W).reSamp f).domCodec
  letI := ((pqKemCcaWireSecW W).reSamp f).pairCodec
  gen_of_asmOn_ops (pqEMF w) (atomicSampCodeR w (by omega) hI) _ concreteCompMapCfmCode
    (CanonKemCcaTag W) R (pqEMF_extOKOn_opB w 35 hw (by omega) RAMMacros.none)
    (atomicSampCodeR_ok35' _ hw hI)
    (pqKemCca_reSamp_queryCodeOKOn W f (by omega) hcap)
    (concreteCompMapCfmCode_ok le_rfl) (redOps_of_redOpsB pqMFOpB R hO) hU (by omega) (by omega)

/-- Width-configured `WireSec` for `pqHkdfPrfIface` ↔ `primSpec + hkdfPrfSpec`. -/
@[expose] def pqHkdfPrfWireSecW (W : CanonWidths) :
    WireSec (primSpec + hkdfPrfSpec) (PrimBaseSpec + hkdfPrfSpec) pqHkdfPrfIface where
  toQ
    | .inl t, x => .inl (t.enc x)
    | .inr c, x => .inr (hkdfPrfOracle.enc c x)
  ofQ
    | .inl q => ⟨.inl (authPTagOfPrimW W q).1, (authPTagOfPrimW W q).2⟩
    | .inr (.eval3 d1 d2 d3) => ⟨.inr false, (vec32ToBv256 d1, vec32ToBv256 d2, vec32ToBv256 d3)⟩
    | .inr (.eval4 d1 d2 d3 d4) =>
        ⟨.inr true, (vec32ToBv256 d1, vec32ToBv256 d2, vec32ToBv256 d3, vec32ToBv256 d4)⟩
  toQ_ofQ
    | .inl q => congrArg Sum.inl (authPTag_enc_ofPrimW W q)
    | .inr (.eval3 d1 d2 d3) => by
        show Sum.inr (HkdfPrfQuery.eval3 (bv256ToVec32 (vec32ToBv256 d1))
          (bv256ToVec32 (vec32ToBv256 d2)) (bv256ToVec32 (vec32ToBv256 d3))) = _
        simp [Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.bv256ToVec32_vec32ToBv256]
    | .inr (.eval4 d1 d2 d3 d4) => by
        show Sum.inr (HkdfPrfQuery.eval4 (bv256ToVec32 (vec32ToBv256 d1))
          (bv256ToVec32 (vec32ToBv256 d2)) (bv256ToVec32 (vec32ToBv256 d3))
          (bv256ToVec32 (vec32ToBv256 d4))) = _
        simp [Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.bv256ToVec32_vec32ToBv256]
  ansFwd
    | .inl t, x, y => authPTagAnsFwd t x y
    | .inr _, _, y => drKeyOfV (ℓ := 0) (Pt := Empty) y
  ansBack
    | .inl t, x, a => t.dec x a
    | .inr _, _, a => drKeyV (ℓ := 0) (Pt := Empty) a
  fwd_back
    | .inl t, x, a => authPTag_ansFwd_dec t x a
    | .inr _, _, a => by cases a; rfl

theorem pqHkdfPrfW_bridgeCompat (W : CanonWidths) :
    @BridgeCompatJ _ _ _ pqHkdfPrfIface (pqHkdfPrfWireSecW W).domCodec
      (pqHkdfPrfWireSecW W).pairCodec _ _ _ _ (pqHkdfPrfWireSecW W).wireIso
      (unifAssocBridge primSpec hkdfPrfSpec) :=
  (pqHkdfPrfWireSecW W).bridgeCompat (unifAssocBridge primSpec hkdfPrfSpec) (fun _ => rfl) <| by
    rintro (t | c) _ <;> rfl

/-- Canonical tag predicate on `pqHkdfPrfIface`. -/
@[expose] def CanonHkdfPrfTag (W : CanonWidths) : pqHkdfPrfIface.Tag → Prop
  | .inl t => CanonAuthPTag W t
  | .inr _ => True

theorem pqHkdfPrfW_ofQ_toQ (W : CanonWidths) (g : pqHkdfPrfIface.Tag)
    (hg : CanonHkdfPrfTag W g) (x : (pqHkdfPrfIface.dom g).denote) :
    (pqHkdfPrfWireSecW W).ofQ ((pqHkdfPrfWireSecW W).toQ g x) = ⟨g, x⟩ := by
  rcases g with t | (⟨⟩ | ⟨⟩)
  · have h := authPTagOfPrimW_enc W t hg x
    change (⟨Sum.inl (authPTagOfPrimW W (t.enc x)).1, (authPTagOfPrimW W (t.enc x)).2⟩ :
      Σ g' : pqHkdfPrfIface.Tag, (pqHkdfPrfIface.dom g').denote) = ⟨.inl t, x⟩
    rw [h]
  · rcases x with ⟨d1, d2, d3⟩
    simp [pqHkdfPrfWireSecW, hkdfPrfOracle, vec32ToBv256_bv256ToVec32]
  · rcases x with ⟨d1, d2, d3, d4⟩
    simp [pqHkdfPrfWireSecW, hkdfPrfOracle, vec32ToBv256_bv256ToVec32]

theorem pqHkdfPrf_reSamp_queryCodeOKOn_ans (W : CanonWidths) (f : SampFn pqHkdfPrfIface)
    {O : ReductionDsl.Ops pqAtomicSig} {w cap Bm : Nat} {M : RAMMacros}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred (reSampI pqHkdfPrfIface f)}
    (U : (reSampI pqHkdfPrfIface f).Tag → Prop)
    (hUW : ∀ g, U g → CanonHkdfPrfTag W g)
    (hAg : ∀ g, U g → ∀ x y,
      (ansBridgeReSamp pqHkdfPrfAnsBridge f).nativeAnsA cap g x y ↔ A g x y)
    (hw : 0 < w) (hcap : Fits w cap) :
    letI := ((pqHkdfPrfWireSecW W).reSamp f).domCodec
    letI := ((pqHkdfPrfWireSecW W).reSamp f).pairCodec
    QueryCodeOKOn (O := O) w M sEnc A Bm U
      ((querySerReSamp (pqHkdfPrfQuerySer hw) f).nativeQueryCode hw cap) :=
  pqQuerySer_queryCodeOKOn_ans lawful_primHkdfPrf_domain
    (querySerReSamp (pqHkdfPrfQuerySer hw) f) ((pqHkdfPrfWireSecW W).reSamp f)
    (fun g _ => by rcases g with _ | (_ | _) <;> rfl)
    (fun g _ _ => by rcases g with _ | (_ | _) <;> rfl)
    hw hcap U hAg (fun g hg x => pqHkdfPrfW_ofQ_toQ W g (hUW g hg) x)

/-- Closed macro-free `RedGenOK1` (`B = 35`, `RAMMacros.none`) on `reSampI pqHkdfPrfIface f`
with custom answer predicate `A` agreeing with `nativeAnsA cap` on `U ⊆ CanonHkdfPrfTag W`. -/
theorem pqHkdfPrf_redGenOK1_ans {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (f : SampFn pqHkdfPrfIface) (w cap : Nat) (hw : 64 ≤ w) (hw' : w ≤ 192)
    (hI : (reSampI pqHkdfPrfIface f).smp = pqSampR w (by omega)) (hcap : Fits w cap)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred (reSampI pqHkdfPrfIface f))
    (U : (reSampI pqHkdfPrfIface f).Tag → Prop)
    (hUW : ∀ g, U g → CanonHkdfPrfTag W g)
    (hAg : ∀ g, U g → ∀ x y,
      (ansBridgeReSamp pqHkdfPrfAnsBridge f).nativeAnsA cap g x y ↔ A g x y)
    (R : CostedReduction pqAtomicOps (reSampI pqHkdfPrfIface f) G Cd rIn aIn aOut out)
    (hU : RedQueriesIn (I := reSampI pqHkdfPrfIface f) U R)
    (hO : redOpsB pqMFOpB R = true) :
    letI := ((pqHkdfPrfWireSecW W).reSamp f).domCodec
    letI := ((pqHkdfPrfWireSecW W).reSamp f).pairCodec
    RedGenOK1 35 w RAMMacros.none sEnc A (pqEMF w)
      (asmExtCodeC (atomicSampCodeR w (by omega) hI)
        ((querySerReSamp (pqHkdfPrfQuerySer (w := w) (by omega)) f).nativeQueryCode (by omega) cap)
        concreteCompMapCfmCode) R :=
  letI := ((pqHkdfPrfWireSecW W).reSamp f).domCodec
  letI := ((pqHkdfPrfWireSecW W).reSamp f).pairCodec
  gen_of_asmOn_ops (pqEMF w) (atomicSampCodeR w (by omega) hI) _ concreteCompMapCfmCode
    U R (pqEMF_extOKOn_opB w 35 hw (by omega) RAMMacros.none)
    (atomicSampCodeR_ok35' _ hw hI)
    (pqHkdfPrf_reSamp_queryCodeOKOn_ans W f U hUW hAg (by omega) hcap)
    (concreteCompMapCfmCode_ok le_rfl) (redOps_of_redOpsB pqMFOpB R hO) hU (by omega) (by omega)

theorem pqHkdfPrf_reSamp_queryCodeOKOn (W : CanonWidths) (f : SampFn pqHkdfPrfIface)
    {O : ReductionDsl.Ops pqAtomicSig} {w cap Bm : Nat} {M : RAMMacros}
    (hw : 0 < w) (hcap : Fits w cap) :
    letI := ((pqHkdfPrfWireSecW W).reSamp f).domCodec
    letI := ((pqHkdfPrfWireSecW W).reSamp f).pairCodec
    QueryCodeOKOn (O := O) w M sEnc ((ansBridgeReSamp pqHkdfPrfAnsBridge f).nativeAnsA cap) Bm
      (CanonHkdfPrfTag W)
      ((querySerReSamp (pqHkdfPrfQuerySer hw) f).nativeQueryCode hw cap) :=
  pqQuerySer_queryCodeOKOn lawful_primHkdfPrf_domain
    (querySerReSamp (pqHkdfPrfQuerySer hw) f) ((pqHkdfPrfWireSecW W).reSamp f)
    (fun g _ => by rcases g with _ | (_ | _) <;> rfl)
    (fun g _ _ => by rcases g with _ | (_ | _) <;> rfl) hw hcap (CanonHkdfPrfTag W)
    (pqHkdfPrfW_ofQ_toQ W)

/-- Closed macro-free `RedGenOK1` (`B = 35`, `RAMMacros.none`) on `reSampI pqHkdfPrfIface f`. -/
theorem pqHkdfPrf_redGenOK1 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (f : SampFn pqHkdfPrfIface) (w cap : Nat) (hw : 64 ≤ w) (hw' : w ≤ 192)
    (hI : (reSampI pqHkdfPrfIface f).smp = pqSampR w (by omega)) (hcap : Fits w cap)
    (R : CostedReduction pqAtomicOps (reSampI pqHkdfPrfIface f) G Cd rIn aIn aOut out)
    (hU : RedQueriesIn (I := reSampI pqHkdfPrfIface f) (CanonHkdfPrfTag W) R)
    (hO : redOpsB pqMFOpB R = true) :
    letI := ((pqHkdfPrfWireSecW W).reSamp f).domCodec
    letI := ((pqHkdfPrfWireSecW W).reSamp f).pairCodec
    RedGenOK1 35 w RAMMacros.none sEnc
      ((ansBridgeReSamp pqHkdfPrfAnsBridge f).nativeAnsA cap) (pqEMF w)
      (asmExtCodeC (atomicSampCodeR w (by omega) hI)
        ((querySerReSamp (pqHkdfPrfQuerySer (w := w) (by omega)) f).nativeQueryCode (by omega) cap)
        concreteCompMapCfmCode) R :=
  letI := ((pqHkdfPrfWireSecW W).reSamp f).domCodec
  letI := ((pqHkdfPrfWireSecW W).reSamp f).pairCodec
  gen_of_asmOn_ops (pqEMF w) (atomicSampCodeR w (by omega) hI) _ concreteCompMapCfmCode
    (CanonHkdfPrfTag W) R (pqEMF_extOKOn_opB w 35 hw (by omega) RAMMacros.none)
    (atomicSampCodeR_ok35' _ hw hI)
    (pqHkdfPrf_reSamp_queryCodeOKOn W f (by omega) hcap)
    (concreteCompMapCfmCode_ok le_rfl) (redOps_of_redOpsB pqMFOpB R hO) hU (by omega) (by omega)

/-- Native macro-free `ExtCodeC` on `reSampI pqKemCcaIface (pqBaseSampFn w hw)`. -/
@[expose] def pqECNatKemCca (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqKemCcaIface (pqBaseSampFn w hw)) :=
  pqECNatReSamp w hw (pqBaseSampFn w hw) rfl (pqKemCcaQuerySer hw) cap

/-- Native macro-free `ExtCodeC` on `reSampI pqHkdfPrfIface (pqBaseSampFn w hw)`. -/
@[expose] def pqECNatHkdfPrf (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqHkdfPrfIface (pqBaseSampFn w hw)) :=
  pqECNatReSamp w hw (pqBaseSampFn w hw) rfl (pqHkdfPrfQuerySer hw) cap

/-! ## §3. Self-Contained Budget Monotonicity for `TargetRAMWithin` & Native HNDL Classes -/

private theorem restrictAnsAt_ramStepWithin_eq_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q S fuel : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (hH : ramRunHaltsAt W w p T Q S ansB memOK post (fuel + 1) c) (hT : T ≤ T') :
    simulateQ (restrictAnsAt (spec := W) ansB)
        (ramStepWithin (spec := W) w RAMMacros.none T' p c) =
      simulateQ (restrictAnsAt (spec := W) ansB)
        (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
  have hNoFault : ∀ st ∈ supportAnsAt (spec := W) ansB
      (ramStepWithin (spec := W) w RAMMacros.none T p c), st ≠ .fault := by
    intro st hst hEq; subst hEq; exact hH.2.2.2.2.2 .fault hst
  unfold ramStepWithin
  cases hpc : p[c.pc]? with
  | none =>
      exact False.elim (hNoFault .fault (by simp [supportAnsAt, ramStepWithin, hpc]) rfl)
  | some instr =>
      have hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T := by
        by_contra hGt
        exact hNoFault .fault (by simp [supportAnsAt, ramStepWithin, hpc, hGt]) rfl
      have hPre' : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T' :=
        le_trans hPre hT
      simp only [hPre, hPre', ↓reduceIte, simulateQ_bind]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun st hst => ?_
      have hPost : match st with
          | .next c' => c'.time ≤ T
          | .halt _ c' => c'.time ≤ T
          | .fault => False := by
        have hMem : (match st with
            | .next c' => if c'.time ≤ T then .next c' else .fault
            | .halt out c' => if c'.time ≤ T then .halt out c' else .fault
            | .fault => .fault) ∈ supportAnsAt (spec := W) ansB
              (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
          unfold supportAnsAt ramStepWithin
          simp only [hpc, hPre, ↓reduceIte, simulateQ_bind, mem_support_bind_iff]
          exact ⟨st, hst, by cases st <;> (dsimp only; try split_ifs) <;> simp⟩
        have hBr := hH.2.2.2.2.2 _ hMem
        cases st with
        | fault => exact hBr
        | next c' =>
            by_cases ht : c'.time ≤ T
            · exact ht
            · simp [ht] at hBr
        | halt out c' =>
            by_cases ht : c'.time ≤ T
            · exact ht
            · simp [ht] at hBr
      cases st with
      | fault => exact False.elim hPost
      | next c' => simp [hPost, le_trans hPost hT]
      | halt out c' => simp [hPost, le_trans hPost hT]

private theorem ramRunHaltsAt_mono_aux {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q Q' S S' : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ}
    {memOK memOK' : Finset ℕ → Prop} {post post' : List Bool → RAMSnapshot r → Prop}
    (hT : T ≤ T') (hQ : Q ≤ Q') (hS : S ≤ S')
    (hMem : ∀ s, memOK s → memOK' s) (hPost : ∀ out sn, post out sn → post' out sn) :
    ∀ {fuel fuel' : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S ansB memOK post fuel c → fuel ≤ fuel' →
      ramRunHaltsAt W w p T' Q' S' ansB memOK' post' fuel' c
  | 0, _, _, hH, _ => False.elim hH
  | _ + 1, 0, _, _, hle => by omega
  | fuel + 1, fuel' + 1, c, hH, hle => by
      obtain ⟨ht, hq, hs, hm, hpre, hstep⟩ := hH
      refine ⟨le_trans ht hT, le_trans hq hQ, le_trans hs hS, hMem _ hm, ?_, ?_⟩
      · unfold ramQueryPreOK at hpre ⊢
        cases hpc : p[c.pc]? with
        | none => trivial
        | some instr =>
            cases instr with
            | query ptr len o ol =>
                simp only [hpc] at hpre
                exact ⟨le_trans hpre.1 hQ, le_trans hpre.2.1 hS, hMem _ hpre.2.2⟩
            | _ => trivial
      · intro st hst
        have hEq := restrictAnsAt_ramStepWithin_eq_of_halts_le ⟨ht, hq, hs, hm, hpre, hstep⟩ hT
        have hst' : st ∈ supportAnsAt (spec := W) ansB
            (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
          unfold supportAnsAt at hst ⊢; rwa [← hEq]
        have hBr := hstep st hst'
        cases st with
        | fault => exact hBr
        | next c' => exact ramRunHaltsAt_mono_aux hT hQ hS hMem hPost hBr (by omega)
        | halt out c' =>
            exact ⟨le_trans hBr.1 hT, le_trans hBr.2.1 hQ, le_trans hBr.2.2.1 hS,
              hMem _ hBr.2.2.2.1, hPost _ _ hBr.2.2.2.2⟩

private theorem ramRunWithin_restrictAnsAt_eq_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q S : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} (hT : T ≤ T') :
    ∀ {fuel f₁ f₂ : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S ansB memOK post fuel c → fuel ≤ f₁ → fuel ≤ f₂ →
      simulateQ (restrictAnsAt (spec := W) ansB)
        (ramRunWithin (spec := W) w RAMMacros.none p T' f₂ c) =
      simulateQ (restrictAnsAt (spec := W) ansB)
        (ramRunWithin (spec := W) w RAMMacros.none p T f₁ c)
  | 0, _, _, _, hH, _, _ => False.elim hH
  | _ + 1, 0, _, _, _, h1, _ => by omega
  | _ + 1, _, 0, _, _, _, h2 => by omega
  | fuel + 1, f₁' + 1, f₂' + 1, c, hH, h1, h2 => by
      dsimp only [ramRunWithin]
      rw [simulateQ_bind, simulateQ_bind, restrictAnsAt_ramStepWithin_eq_of_halts_le hH hT]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun st hst => ?_
      have hBr := hH.2.2.2.2.2 st hst
      cases st with
      | fault => exact False.elim hBr
      | halt _ _ => rfl
      | next c' => exact ramRunWithin_restrictAnsAt_eq_of_halts_le hT hBr (by omega) (by omega)

/-- Budget monotonicity of `TargetRAMWithin` in `(T, Q, D)`. -/
theorem targetRAMWithin_mono {ι : Type} {W : OracleSpec ι} {In Out : Type}
    [BitCodec In] [BitCodec Out] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w n_in T T' Q Q' D D' : ℕ} {ansB : W.Domain → ℕ}
    {f : In → OracleComp (unifSpec + W) Out}
    (hTgt : TargetRAMWithin W w n_in ansB T Q D f)
    (hT : T ≤ T') (hQ : Q ≤ Q') (hD : D ≤ D') :
    TargetRAMWithin W w n_in ansB T' Q' D' f := by
  obtain ⟨Sp, r, p, dOut, hBits, hInputs⟩ := hTgt
  refine ⟨Sp, r, p, dOut, le_trans hBits hD, fun x hx => ?_⟩
  obtain ⟨⟨c₀, hLoad, hRun⟩, hEq⟩ := hInputs x hx
  refine ⟨⟨c₀, hLoad, ramRunHaltsAt_mono_aux hT hQ le_rfl (fun _ h => h) (fun _ _ h => h) hRun hT⟩, ?_⟩
  unfold eqOnAnsAt evalOracleRAM ramRunPhase at hEq ⊢
  rw [hLoad] at hEq ⊢
  rw [simulateQ_bind, ramRunWithin_restrictAnsAt_eq_of_halts_le hT hRun le_rfl hT, ← simulateQ_bind]
  exact hEq

theorem kemIndCcaNativeRAMWithin_mono {w T T' D D' : ℕ} {A : KemIndCcaAdv}
    (h : KemIndCcaNativeRAMWithin w T D A) (hT : T ≤ T') (hD : D ≤ D') :
    KemIndCcaNativeRAMWithin w T' D' A := by
  obtain ⟨g, hTgt, hEq⟩ := h
  exact ⟨g, targetRAMWithin_mono hTgt hT le_rfl hD, hEq⟩

theorem hkdfPrfNativeRAMWithin_mono {w T T' D D' : ℕ} {A : HkdfPrfAdv}
    (h : HkdfPrfNativeRAMWithin w T D A) (hT : T ≤ T') (hD : D ≤ D') :
    HkdfPrfNativeRAMWithin w T' D' A := by
  obtain ⟨g, hTgt, hEq⟩ := h
  exact ⟨g, targetRAMWithin_mono hTgt hT le_rfl hD, hEq⟩

/-! ## §4. Impossibility of Native `w ≤ 255` Word-RAM Membership for Raw `hndlCtCollSpecAdv` -/

/-- Predicate detecting `unifSpec` coin draws with range upper bound `≥ 2 ^ w`. -/
@[expose] def isLargeUnif (w : ℕ) {ι : Type} : (ℕ ⊕ ι) → Bool
  | .inl u => decide (2 ^ w ≤ u)
  | .inr _ => false

private theorem ramDataFits_set {r w : ℕ} {d : RAMData r} (hd : RAMDataFits w d)
    (i : Fin r) {v : ℕ} (hv : Fits w v) : RAMDataFits w (d.set i v) := by
  refine ⟨fun j => ?_, hd.2⟩
  dsimp only [RAMData.set, Function.update]
  split_ifs with h
  · subst h; exact hv
  · exact hd.1 j

private theorem ramStep_no_largeUnif_and_fits {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} (p : RAMProgram r) (c : RAMCfg r) (hFits : RAMDataFits w c.data) :
    IsQueryBoundP (ramStep (spec := spec) w RAMMacros.none p c)
      (fun q => isLargeUnif w q = true) 0 ∧
    ∀ st ∈ support (ramStep (spec := spec) w RAMMacros.none p c),
      match st with
      | .next c' => RAMDataFits w c'.data
      | _ => True := by
  unfold ramStep
  cases hpc : p[c.pc]? with
  | none =>
      exact ⟨isQueryBoundP_pure _ _ _, fun st hst => by simp at hst; subst hst; trivial⟩
  | some instr =>
      cases instr with
      | const d v =>
          refine ⟨isQueryBoundP_pure _ _ _, fun st hst => ?_⟩
          simp only [mem_support_pure_iff] at hst; subst hst
          split_ifs with hv
          · exact ramDataFits_set hFits d hv
          · trivial
      | copy d s =>
          refine ⟨isQueryBoundP_pure _ _ _, fun st hst => ?_⟩
          simp only [mem_support_pure_iff] at hst; subst hst
          exact ramDataFits_set hFits d (hFits.1 s)
      | bin f d i j =>
          refine ⟨isQueryBoundP_pure _ _ _, fun st hst => ?_⟩
          simp only [mem_support_pure_iff] at hst; subst hst
          split_ifs with hv
          · exact ramDataFits_set hFits d hv
          · trivial
      | load d a =>
          refine ⟨isQueryBoundP_pure _ _ _, fun st hst => ?_⟩
          simp only [mem_support_pure_iff] at hst; subst hst
          exact ramDataFits_set hFits d (hFits.2 _)
      | store a s =>
          refine ⟨isQueryBoundP_pure _ _ _, fun st hst => ?_⟩
          simp only [mem_support_pure_iff] at hst; subst hst
          refine ⟨hFits.1, fun addr => ?_⟩
          dsimp only [Function.update]
          split_ifs with h
          · subst h; exact hFits.1 s
          · exact hFits.2 addr
      | jump t =>
          refine ⟨isQueryBoundP_pure _ _ _, fun st hst => ?_⟩
          simp only [mem_support_pure_iff] at hst; subst hst; exact hFits
      | branch cnd t =>
          refine ⟨isQueryBoundP_pure _ _ _, fun st hst => ?_⟩
          simp only [mem_support_pure_iff] at hst; subst hst; exact hFits
      | rand d s =>
          have hSmall : isLargeUnif w (ι := spec.Domain) (.inl (c.data.regs s)) = false := by
            have hlt : c.data.regs s < 2 ^ w := hFits.1 s
            simp [isLargeUnif]; omega
          constructor
          · refine (isQueryBoundP_bind (m := 0) (n := 0) ?_ fun v _ =>
              isQueryBoundP_pure _ _ _).mono (by omega)
            change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + spec)
              (.inl (c.data.regs s)))) (fun q => isLargeUnif w q = true) 0
            rw [isQueryBoundP_query_iff]
            simp [hSmall]
          · intro st hst
            simp only [mem_support_bind_iff, mem_support_pure_iff] at hst
            obtain ⟨v, -, rfl⟩ := hst
            split_ifs with hv
            · exact ramDataFits_set hFits d hv
            · trivial
      | query ptr len out outLen =>
          dsimp only
          split_ifs with hF
          · cases hDec : BitCodec.decode (α := spec.Domain)
                (MainSecurity.unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
            | none =>
                exact ⟨isQueryBoundP_pure _ _ _, fun st hst => by simp at hst; subst hst; trivial⟩
            | some qr =>
                dsimp only
                constructor
                · refine (isQueryBoundP_bind (m := 0) (n := 0) ?_ fun _ _ =>
                    by split_ifs <;> exact isQueryBoundP_pure _ _ _).mono (by omega)
                  change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + spec)
                    (.inr qr.1))) (fun q => isLargeUnif w q = true) 0
                  rw [isQueryBoundP_query_iff]
                  simp [isLargeUnif]
                · intro st hst
                  simp only [mem_support_bind_iff] at hst
                  obtain ⟨ans, -, hst⟩ := hst
                  split_ifs at hst with hOk
                  · simp only [mem_support_pure_iff] at hst; subst hst
                    refine ⟨fun j => ?_, fun addr => ?_⟩
                    · dsimp only [Function.update]
                      split_ifs with h
                      · subst h; exact hOk.1
                      · exact hFits.1 j
                    · dsimp only [MainSecurity.writeWords]
                      split_ifs with hIn
                      · set bs := BitCodec.encode (⟨qr.1, ans⟩ : Σ q : spec.Domain, spec.Range q)
                        have hget : (packBits w bs).getD (addr - c.data.regs out) 0 ∈ packBits w bs := by
                          rw [List.getD_eq_getElem?_getD,
                            List.getElem?_eq_getElem (by omega), Option.getD_some]
                          exact List.getElem_mem _
                        exact packBits_mem_lt bs hget
                      · exact hFits.2 addr
                  · simp only [mem_support_pure_iff] at hst; subst hst; trivial
          · exact ⟨isQueryBoundP_pure _ _ _, fun st hst => by simp at hst; subst hst; trivial⟩
      | «macro» id ptr len out outLen =>
          dsimp only
          split_ifs
          · simp only [RAMMacros.none, simulateQ_pure, pure_bind]
            exact ⟨isQueryBoundP_pure _ _ _, fun st hst => by simp at hst; subst hst; trivial⟩
          · exact ⟨isQueryBoundP_pure _ _ _, fun st hst => by simp at hst; subst hst; trivial⟩
      | halt ptr len =>
          dsimp only
          split_ifs <;>
            exact ⟨isQueryBoundP_pure _ _ _, fun st hst => by simp at hst; subst hst; trivial⟩

private theorem ramRunWithin_no_largeUnif {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} (p : RAMProgram r) :
    ∀ (fuel : ℕ) (c : RAMCfg r), RAMDataFits w c.data →
      IsQueryBoundP (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c)
        (fun q => isLargeUnif w q = true) 0
  | 0, _, _ => isQueryBoundP_pure _ _ _
  | fuel + 1, c, hFits => by
      dsimp only [ramRunWithin]
      have hStep : IsQueryBoundP (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)
          (fun q => isLargeUnif w q = true) 0 ∧
          ∀ st ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
            match st with
            | .next c' => RAMDataFits w c'.data
            | _ => True := by
        unfold ramStepWithin
        cases hpc : p[c.pc]? with
        | none =>
            exact ⟨isQueryBoundP_pure _ _ _, fun st hst => by simp at hst; subst hst; trivial⟩
        | some instr =>
            dsimp only
            split_ifs with hPre
            · obtain ⟨hB, hF⟩ := ramStep_no_largeUnif_and_fits (spec := spec) p c hFits
              constructor
              · refine (isQueryBoundP_bind (m := 0) (n := 0) hB fun st _ => ?_).mono (by omega)
                cases st with
                | fault => exact isQueryBoundP_pure _ _ _
                | halt _ _ => dsimp only; split_ifs <;> exact isQueryBoundP_pure _ _ _
                | next _ => dsimp only; split_ifs <;> exact isQueryBoundP_pure _ _ _
              · intro st hst
                simp only [mem_support_bind_iff] at hst
                obtain ⟨st₀, hst₀, hst⟩ := hst
                have hF₀ := hF st₀ hst₀
                cases st₀ with
                | fault =>
                    dsimp only at hst
                    simp only [mem_support_pure_iff] at hst; subst hst; trivial
                | halt _ _ =>
                    dsimp only at hst
                    split_ifs at hst <;> (simp only [mem_support_pure_iff] at hst; subst hst; trivial)
                | next c' =>
                    dsimp only at hst hF₀
                    split_ifs at hst <;> (simp only [mem_support_pure_iff] at hst; subst hst; first | exact hF₀ | trivial)
            · exact ⟨isQueryBoundP_pure _ _ _, fun st hst => by simp at hst; subst hst; trivial⟩
      refine (isQueryBoundP_bind (m := 0) (n := 0) hStep.1 fun st hst => ?_).mono (by omega)
      have hF := hStep.2 st hst
      cases st with
      | fault => exact isQueryBoundP_pure _ _ _
      | halt _ _ => exact isQueryBoundP_pure _ _ _
      | next c' => exact ramRunWithin_no_largeUnif p fuel c' hF

private theorem isQueryBoundP_restrictAnsAt_no_largeUnif {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {ansB : spec.Domain → ℕ} {α : Type} (oa : OracleComp (unifSpec + spec) α)
    (h : IsQueryBoundP oa (fun q => isLargeUnif w q = true) 0) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec) ansB) oa)
      (fun q => isLargeUnif w q = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp only [simulateQ_pure]
      exact isQueryBoundP_pure _ _ _
  | query_bind q k ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      simp only [simulateQ_query_bind]
      cases q with
      | inl u =>
          have hFalse : isLargeUnif w (ι := spec.Domain) (.inl u) = false := by
            by_cases hU : isLargeUnif w (ι := spec.Domain) (.inl u) = true
            · simp [hU] at h
            · exact Bool.eq_false_iff.mpr hU
          have hk : ∀ a, IsQueryBoundP (k a) (fun q => isLargeUnif w q = true) 0 := by
            simpa [hFalse] using h
          refine (isQueryBoundP_bind (m := 0) (n := 0) ?_ fun a _ => ih a (hk a)).mono (by omega)
          change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt spec ansB)
            (.inl u))) (fun q => isLargeUnif w q = true) 0
          rw [isQueryBoundP_query_iff]
          simpa [isLargeUnif] using hFalse
      | inr q' =>
          have hFalse : isLargeUnif w (ι := spec.Domain) (.inr q') = false := rfl
          have hk : ∀ a, IsQueryBoundP (k a) (fun q => isLargeUnif w q = true) 0 := by
            simpa [hFalse] using h
          refine (isQueryBoundP_bind (m := 0) (n := 0) ?_ fun a _ => ih a (hk a)).mono (by omega)
          change IsQueryBoundP (Subtype.val <$> liftM (OracleSpec.query
            (spec := unifSpec + MainSecurity.specAnsAt spec ansB) (.inr q')))
            (fun q => isLargeUnif w q = true) 0
          rw [map_eq_bind_pure_comp]
          refine (isQueryBoundP_bind (m := 0) (n := 0) ?_ fun _ _ =>
            isQueryBoundP_pure _ _ _).mono (by omega)
          rw [isQueryBoundP_query_iff]
          simp [isLargeUnif]

private theorem evalOracleRAM_no_largeUnif {ι : Type} {spec : OracleSpec ι} {In Out : Type}
    [BitCodec In] [BitCodec Out] [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} (p : RAMProgram r) (dOut : Out) (x : In) :
    IsQueryBoundP (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x)
      (fun q => isLargeUnif w q = true) 0 := by
  unfold evalOracleRAM ramRunPhase
  cases hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) with
  | none =>
      simp only [pure_bind]
      exact isQueryBoundP_pure _ _ _
  | some c₀ =>
      have hFits : RAMDataFits w c₀.data := ramDataFits_ramLoad (ramDataFits_empty w r) hLoad
      refine (isQueryBoundP_bind (m := 0) (n := 0) (ramRunWithin_no_largeUnif p T c₀ hFits)
        fun o _ => ?_).mono (by omega)
      cases o with
      | none => exact isQueryBoundP_pure _ _ _
      | some p' =>
          rcases p' with ⟨out, _⟩
          dsimp only
          cases BitCodec.decode (α := Out) out <;> exact isQueryBoundP_pure _ _ _

private theorem query_bind_inj {ι : Type} {spec : OracleSpec ι} {α : Type}
    {q₁ q₂ : spec.Domain} {k₁ : spec.Range q₁ → OracleComp spec α}
    {k₂ : spec.Range q₂ → OracleComp spec α}
    (h : (liftM (OracleSpec.query (spec := spec) q₁) >>= k₁) =
      (liftM (OracleSpec.query (spec := spec) q₂) >>= k₂)) : q₁ = q₂ := by
  have h' := congrArg (OracleComp.construct (C := fun _ => Option spec.Domain)
    (fun _ => none) (fun q _ _ => some q)) h
  exact Option.some.inj h'

private theorem head_unif_lt_of_restrictAnsAt_no_largeUnif
    {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec (W₁ + W₂).Domain] [BitCodec (Σ q : (W₁ + W₂).Domain, (W₁ + W₂).Range q)]
    {w u₀ : ℕ} {ansB : (W₁ + W₂).Domain → ℕ} {α : Type}
    {oa : OracleComp (unifSpec + (W₁ + W₂)) α}
    {k₀ : unifSpec.Range u₀ → OracleComp ((unifSpec + W₁) + W₂) α}
    (hNoLarge : IsQueryBoundP (simulateQ (restrictAnsAt (spec := W₁ + W₂) ansB) oa)
      (fun q => isLargeUnif w q = true) 0)
    (hHead : simulateQ (routeUnifAssoc W₁ W₂) oa =
      (liftM (OracleSpec.query (spec := (unifSpec + W₁) + W₂) (Sum.inl (Sum.inl u₀))) >>= k₀)) :
    u₀ < 2 ^ w := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp only [simulateQ_pure] at hHead
      have h' := congrArg (OracleComp.construct (C := fun _ => Option ((unifSpec + W₁) + W₂).Domain)
        (fun _ => none) (fun q _ _ => some q)) hHead
      cases h'
  | query_bind q k _ =>
      cases q with
      | inl u =>
          rw [simulateQ_query_bind] at hHead hNoLarge
          have hq : (Sum.inl (Sum.inl u) : ((unifSpec + W₁) + W₂).Domain) = Sum.inl (Sum.inl u₀) :=
            query_bind_inj (by simpa [routeUnifAssoc] using hHead)
          have hu : u = u₀ := Sum.inl.inj (Sum.inl.inj hq)
          subst hu
          have hNoLarge' : IsQueryBoundP
              (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (W₁ + W₂) ansB)
                (Sum.inl u)) >>= fun a => simulateQ (restrictAnsAt (spec := W₁ + W₂) ansB) (k a))
              (fun q => isLargeUnif w q = true) 0 := by
            simpa [restrictAnsAt] using hNoLarge
          rw [isQueryBoundP_query_bind_iff] at hNoLarge'
          by_contra hGe
          have hGe' : 2 ^ w ≤ u := Nat.le_of_not_lt hGe
          have hT : isLargeUnif w (ι := (W₁ + W₂).Domain) (.inl u) = true := by
            simp [isLargeUnif, hGe']
          simp [hT] at hNoLarge'
      | inr q' =>
          cases q' with
          | inl q₁ =>
              rw [simulateQ_query_bind] at hHead
              have hq : (Sum.inl (Sum.inr q₁) : ((unifSpec + W₁) + W₂).Domain) = Sum.inl (Sum.inl u₀) :=
                query_bind_inj (by simpa [routeUnifAssoc] using hHead)
              cases hq
          | inr q₂ =>
              rw [simulateQ_query_bind] at hHead
              have hq : (Sum.inr q₂ : ((unifSpec + W₁) + W₂).Domain) = Sum.inl (Sum.inl u₀) :=
                query_bind_inj (by simpa [routeUnifAssoc] using hHead)
              cases hq

/-- **Impossibility of native `w ≤ 255` word-RAM membership for raw `hndlCtCollSpecAdv`:**
its very first coin draw is `unifSpec` query `2 ^ 256 - 1`, which exceeds every `w`-bit register
bound `2 ^ w` when `w ≤ 255` (in particular across the entire `RAMWordWindow w` range
`64 ≤ w ≤ 192`). Hence Word-RAM lifting of `ctColl` must compile an `evalDist`-equivalent native
adversary using `w`-bit `.rand` draws (`CtCollNat.ctCollNat`). -/
theorem not_kemIndCcaNativeRAMWithin_hndlCtCollSpecAdv {w T D : ℕ} (hw : w ≤ 255) :
    ¬ KemIndCcaNativeRAMWithin w T D hndlCtCollSpecAdv := by
  rintro ⟨g, ⟨Sp, r, p, dOut, _, hRun⟩, hEq⟩
  let x : Bytes × Bytes × Bytes := ([], [], [])
  have hx : (BitCodec.encode x).length ≤ ramWireMin := by decide
  have hEqAns := (hRun x hx).2
  have hNoLargeRAM : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + kemCcaSpec)
        (ansBudgetSum primAnsBudget kemCcaAnsBudget))
        (evalOracleRAM (spec := primSpec + kemCcaSpec) w RAMMacros.none p dOut T x))
      (fun q => isLargeUnif w q = true) 0 :=
    isQueryBoundP_restrictAnsAt_no_largeUnif _ (evalOracleRAM_no_largeUnif p dOut x)
  have hNoLargeG : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + kemCcaSpec)
        (ansBudgetSum primAnsBudget kemCcaAnsBudget)) (g x))
      (fun q => isLargeUnif w q = true) 0 := by
    unfold eqOnAnsAt at hEqAns
    rwa [← hEqAns]
  have hHeadEq : simulateQ (routeUnifAssoc primSpec kemCcaSpec) (g x) =
      hndlCtCollSpecAdv.run [] [] [] := (hEq [] [] [] hx).symm
  have hUnif : ∃ k : unifSpec.Range (2 ^ 256 - 1) → ProbComp (BitVec 256),
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) =
        (liftM (OracleSpec.query (spec := unifSpec) (2 ^ 256 - 1)) >>= k) := by
    have hGen : ∀ (n m : ℕ) [hn : NeZero n] (e : Fin n ≃ BitVec 256), n = m + 1 →
        ∃ k : unifSpec.Range m → ProbComp (BitVec 256),
          (SampleableType.ofEquiv e).selectElem =
            (liftM (OracleSpec.query (spec := unifSpec) m) >>= k) := by
      intro n m hn e hnm
      cases n with
      | zero => exact absurd rfl hn.out
      | succ n' =>
          have hEqM : n' = m := Nat.succ.inj hnm
          subst hEqM
          refine ⟨fun u => pure (e u), ?_⟩
          change e <$> $[0..n'] = _
          rw [map_eq_bind_pure_comp]
          rfl
    exact hGen (FinEnum.card (BitVec 256)) (2 ^ 256 - 1)
      (FinEnum.equiv (α := BitVec 256)).symm (by rw [FinEnum.card_bitVec 256]; decide)
  have hCtHead : ∃ k₀ : unifSpec.Range (2 ^ 256 - 1) →
      OracleComp (PrimBaseSpec + kemCcaSpec) Bool,
      hndlCtCollSpecAdv.run [] [] [] =
        (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec)
          (Sum.inl (Sum.inl (2 ^ 256 - 1)))) >>= k₀) := by
    obtain ⟨k, hk⟩ := hUnif
    have hEmbedQ : ∀ {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
        (m : ℕ) (f : unifSpec.Range m → ProbComp α),
        embedUnifTo (C := C) (liftM (OracleSpec.query (spec := unifSpec) m) >>= f) =
          (liftM (OracleSpec.query (spec := PrimBaseSpec + C) (.inl (.inl m))) >>= fun u =>
            embedUnifTo (C := C) (f u)) := fun _ _ => rfl
    unfold hndlCtCollSpecAdv kemCcaAdvPqxdhToSpec ctCollAdv
      SignalPqxdh.sampleCoins32 SignalPqxdh.sampleBytes32
    dsimp only
    rw [hk, map_eq_bind_pure_comp, bind_assoc, hEmbedQ]
    simp only [bind_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ := hCtHead
  have hlt : 2 ^ 256 - 1 < 2 ^ w :=
    head_unif_lt_of_restrictAnsAt_no_largeUnif hNoLargeG (hHeadEq.trans hk₀)
  have hPow : 2 ^ w ≤ 2 ^ 255 := Nat.pow_le_pow_right (by omega) hw
  have h255 : 2 ^ 255 ≤ 2 ^ 256 - 1 := by decide
  omega

end Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase
