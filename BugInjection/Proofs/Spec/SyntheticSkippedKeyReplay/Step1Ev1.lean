/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.NoFullExplains

/-!
# Call-1 Send Collision Discharge (`¬ NextEventCollides` at `ev1`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open Symbolic.Swarm.CREF
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0 compTag4 compSha256Rows)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (cliSetupMatchesPinned_satisfiable_of_plausible compHooks0 compRecordsI0)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_kyberCorrectOn)
open ByteSpecs
open Symbolic.BugInjection.Proofs.Common443.CompRTag
open Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj
open Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
open Symbolic.Swarm.COMPOSED

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## Prefix Collision Excuse Dischargers (`¬ CollisionAfterExplainedPrefix`) -/

def ev0InHexStr : String := "ae08000000000000000000000000000000000000000000000000000000000000000000000000000000000700000005b6b88896bce6c272053abf1c7717aca151d472728303ff4cea12496c9fe3141869bd5891fb74c6ab969cbb275643757eb87c43d18ff4a4f96475aa80e253966864eacf3f8ca74482c929aff17f29f29d6d65e2e8b1512e773bbd4c0a99aac10a0900000008a8730e936458010cbc88c960d7a881b950bc17a672b3fac32a101b1f71999337b6e9e6a5e9e0cd84f17c3bf26762c49d9638829de6a1a1f77453744234a8b4af726b649007d42a68edc976345c23a459c23264aa159791038345a7c27a5c509fa9fb3ba171b34e6a7815f93ba5f67dfeca5ad7dc4d176c432d07786f116e203174fb7820529314bcc0a68d11a25e7a5d9adca5608966b64cb8ac3672ef6a85e79421cb25175a4727fe185598677c5d6666d6021e1f171147f0b543d7b4ae224674e7377d5914e665644743a178fc6e5cea0d715cbb5c219d87c17016e03d8c76a8edc084edb28d748a6dd97b11e596bf67937ca8289f9b7c1ab3c709ac25ca09ac33289b4f86241206b22bdcd82e35f0235278409e81748d19358cf52b4be4565f84b4dc368771e4b12259bc0a3b11270b26f1027d32f5587316a4c2555e0f4537af0815a6fc6c58e590d2a4206d5c297221076c57b8d8312fec25c0f091798c61b5040962d06100c31687a50aa3ac81b99bf049e77a227e5c1eb2523a6a11b34d86c76249976e41487185841be414243b7e52c84fbe667583073b2d5852cfe9747ae705ad2394ef520946ab538ab6a09c535961749e96126e9830741e6481a22808b889b77267853ec56a02da16987c1b61c850d5dbc84ee31131b332055549566033619c7a8eec2ca2e130c19881b130b48242643e5c62c5f37288b401e537b648a445702135d28143f109ba0c6acdbe193b52862b054633c060ce18905783d732bce07b7068746cf033e394ab000152887638e3f13465341fe9c3297e5c2cdca7b63b26526b250580b67451550ca05531bcb5ad2703265e644af5e5ca67b374778b7d913bb337165ce5c78cb91c5d8a7acff257118da58fa5a5266312c6697a25feb2ae4206c841299eb74c53ae607c85f721602c9825218961654f4716003af2905f69add5ca5ee8f44477264255e14a83693a282616930bac094095ca61c10ec1a4c243a4bef60d41d796b92659dd4b67a6b87815949462664bc1868ff04941f6e1aa69e44005171971b2cd5f7a10a969bbcc888ca6792892d715ad29a6bd219e3228287a28ad875726de89225815797e8097d67070c13abfb3979892596448095fc0bb775d86a8a5bc162292424cb26fec92929bac02db3bcba5fc9fe5142af9967ab202708f356a3542498692af1b1461fce48f6fc42a4c13161319642f6310b5806ad89928b32a1bea507c9951b458bb609a41a1a35bc63ac01c568c3188b61041625016840f07782e9bc986c61516a4037cf7273d5c9c6b1a0a664443b7b288353c81798b37cea23c3ab53b1893264bc83b726d3150420b0d86ecbffaf30c48abb58d46020b2c63f961459925a54d1b5aed591e0580aed62b288806ac5f668c535107de569d880ccaff8b1150f824dd68b8f8bab78f9922d94686a893a25b265279f16f329a5a0e9960edc4154a3455d173479ddaca879292b38cb5fbb1bb316662dbe31217518636171eff503f5a32582ffcc1ac0234acea7e385442844051a4d44b8ea2576976743e3092b2e50c1064a74115afe0dc310fb38d47875f10430e3d9386a8f6c30f87253762bfd13b5b486947a12b3eb996a336e259d982272caacd0b2c4a73e8a6ebc8062a25cba4d477aadbbdb103afc766c9df6a625144a6f3783fa8fb4191bc5ec1083b8a73388c86ab13e93ed48712e6f1037390421c1420f10a41f120424613594ed66b20b9c33351c986538fa1d88e2aac22867c63cbe93b6fb790f3a8bc2ce35860f69f336a794e8780b9e65d47926ccb491316d414e8e235b88bcd2f07553933c9025a95723c115dfaad6829895175a5d26527b9581703e2c47c5282a0aa627040c6f7908dbf26cfc56234f1f9367239994fab555e92038d6c50966abf0fc924df048b02349a4bc59c0829b8d82c42cfa17bbf21cf82eb1bcb831d861a48dc3923ed84cce4a615c26b70b789b91db06a9cc7324c8baa0fd86a52d4b2903b015d8bb4b609851c83827f61caea67589d1276875b1ae8357ce642a518a60eed25a2fc38aca90b6f1359877b4a45b92b725e75879ba2affc0509e4896a4c5c7b28d6379136596c0a0c8e6852e0bc0ae8da3b390a9d5535c4bff1ad3018492d1aa7990646e22a7e799537aa50c6bf4264bf61989f8970009132541c7a43c12b7870f8696f7897bdbfd21a75192619a4446a9f08c71920b06b6b8fa823fe8e9f5be716f812b65c57f00bd46aba4abb8012a4f95d32fe23831c670012de11b2bef6a62c66f235c0673a229a13bc0a258da1a2750505f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62"
def ev0Wrap : HwBytes := hexBytes ev0InHexStr
def ev0InChars : List Char := chars_of_hex_def ev0Wrap
theorem ev0InHexStr_eq : ev0InHexStr = String.ofList ev0InChars := rfl
def ev0InFast : HwBytes := hexBytes.go hexDigit ev0InChars
theorem ev0_input_eq_fast : ev0.input = ev0InFast := by
  change hexBytes ev0InHexStr = _
  rw [ev0InHexStr_eq, hexBytes_ofList]; rfl

theorem bundlePreKeyIds_ev0 : bundlePreKeyIds ev0.input = bundlePreKeyIds ev0InFast := by
  rw [ev0_input_eq_fast]

theorem ev0_input_getElem4_ne_one : ev0.input[4]? ≠ some 1 := by
  rw [ev0_input_eq_fast]; decide +kernel

theorem ev1_input_len : ev1.input.length = 5 := by
  have h : ev1.input = hexBytes.go hexDigit ['6','6','6','9','7','2','7','3','7','4'] := by
    change hexBytes "6669727374" = _
    rw [show "6669727374" = String.ofList ['6','6','6','9','7','2','7','3','7','4'] from rfl, hexBytes_ofList]
  rw [h]; rfl

theorem ev2_input_len : ev2.input.length = 6 := by
  have h : ev2.input = hexBytes.go hexDigit ['7','3','6','5','6','3','6','f','6','e','6','4'] := by
    change hexBytes "7365636f6e64" = _
    rw [show "7365636f6e64" = String.ofList ['7','3','6','5','6','3','6','f','6','e','6','4'] from rfl, hexBytes_ofList]
  rw [h]; rfl

theorem bytes_rec_gAll (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (u : DY.Bytes) : u.rec (concretizeAll i S g) = gamma' i S g u := rfl

theorem gamma'_randTerm (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts sz : Nat) (hsz : sz ≠ 0) :
    gamma' i S g (randTerm ts sz) =
      { bytes := g.σ ts sz, shape := randTerm ts sz, memo := [(randTerm ts sz, randTerm ts sz, g.σ ts sz)] } := by
  unfold gamma' randTerm
  show ((({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes).pack).rec (concretizeAll i S g)) = _
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)]
  simp only [concretizeRandom, node, List.flatMap_nil, hsz, ↓reduceIte]

theorem assumedInjective_lit (x : DY.Literal.Literal.SubF DY.Bytes) :
    assumedInjective x.pack = false := by
  unfold assumedInjective DY.Literal.Literal.SubF.pack
  rw [DY.BytesView.view?_pack_eq_none DY.Random.Random x,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF x,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.Dh.SubF x,
      DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF x,
      DY.BytesView.view?_pack_eq_none DY.SymEnc.Enc.SubF x,
      DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF x,
      DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF x,
      DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF x]
  rfl

theorem assumedInjective_concat (x : DY.Concat.Concat.SubF DY.Bytes) :
    assumedInjective x.pack = false := by
  unfold assumedInjective DY.Concat.Concat.SubF.pack
  rw [DY.BytesView.view?_pack_eq_none DY.Random.Random x,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF x,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.Dh.SubF x,
      DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF x,
      DY.BytesView.view?_pack_eq_none DY.SymEnc.Enc.SubF x,
      DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF x,
      DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF x,
      DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF x]
  rfl

theorem length_flatMap_toBEBytes4 :
    ∀ l : List (BitVec 32), (l.flatMap (ByteSpecs.toBEBytes 4)).length = 4 * l.length
  | [] => rfl
  | _ :: ws => by
    simp only [List.flatMap_cons, List.length_append, ByteSpecs.toBEBytes, List.length_ofFn,
      length_flatMap_toBEBytes4 ws, List.length_cons]
    omega

theorem length_byteSpecs_hmacWith
    (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState) (k m : HwBytes) :
    (ByteSpecs.hmacWith F k m).length = 32 := by
  unfold ByteSpecs.hmacWith ByteSpecs.sha256With
  rw [length_flatMap_toBEBytes4, List.Vector.toList_length]

def localAliceStartState (tr : ExecTrace) (b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) : DY.Libsignal.TripleRatchet.TRState :=
  let dhsA := randTerm (tr.length + 2) 32
  let (rkA, cksA) := DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk dhsA
  { peer := b
    myIk := DY.Libsignal.PQXDH.serializedIk o.ikA
    peerIk := DY.Libsignal.PQXDH.serializedIk o.ikB
    rk := rkA
    dhs := dhsA
    cks := cksA
    ns := 0
    pn := 0
    sid := DY.Concat.concat (DY.DiffieHellman.dhPk dhsA) o.keys.rk
    initiator := true
    rIdx := 1
    recv := [{ ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }]
    spqr := DY.Spqr.spqrInit o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B }

def localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) : ExecTrace :=
  let dhsA := randTerm (tr.length + 2) 32
  let stA := localAliceStartState tr b o
  ((((((((tr.append (CompTrace.RndE 32)).append (CompTrace.RndE 32)).append (CompTrace.RndE 32)).append
    (CompTrace.NetE o.ek)).append (CompTrace.NetE o.ct)).append
    (CompTrace.PQEvE (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
    (CompTrace.TREvE (.InitSession a b (DY.DiffieHellman.dhPk dhsA) o.spk))).append
    (CompTrace.CEvE (.HandshakeSession (stA.sessionInfo a) (tr.length + 5)))).append (CompTrace.TRStE a stA)

theorem length_append_entry {T : Type} [DY.ExecTraceTypes.Has T] (tr : ExecTrace) (x : T) :
    (tr.append x).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem at?_append_eq_of_eq {T S : Type} [DY.ExecTraceTypes.Has T] [DY.ExecTraceTypes.Has S]
    (tr : ExecTrace) (x : S) {i : Nat} (hi : i = tr.length) :
    ((tr.append x).at? i : Option T) = DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) := by
  subst hi; exact Symbolic.Swarm.CREF.at?_append_length tr x

local macro "at?_localAliceStartTr_tac" : tactic =>
  `(tactic| (dsimp only [localAliceStartTr]
             repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
             rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry]; try omega)]
             rfl))

theorem newIndices_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    newIndices tr (localAliceStartTr tr a b o) =
      [tr.length, tr.length + 1, tr.length + 2, tr.length + 3, tr.length + 4,
       tr.length + 5, tr.length + 6, tr.length + 7, tr.length + 8] := by
  unfold newIndices
  have hlen : (localAliceStartTr tr a b o).length = tr.length + 9 := by
    dsimp only [localAliceStartTr]; simp only [length_append_entry]
  rw [hlen, Nat.add_sub_cancel_left]; simp [List.range', Nat.add_assoc]

theorem newRandoms_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    newRandoms tr (localAliceStartTr tr a b o) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) 32, 32), (randTerm (tr.length + 2) 32, 32)] := by
  unfold newRandoms; rw [newIndices_localAliceStartTr]
  have h0 : ((localAliceStartTr tr a b o).at? tr.length : Option DY.Random.ExecEntryT) = some (CompTrace.RndE 32) := by at?_localAliceStartTr_tac
  have h1 : ((localAliceStartTr tr a b o).at? (tr.length + 1) : Option DY.Random.ExecEntryT) = some (CompTrace.RndE 32) := by at?_localAliceStartTr_tac
  have h2 : ((localAliceStartTr tr a b o).at? (tr.length + 2) : Option DY.Random.ExecEntryT) = some (CompTrace.RndE 32) := by at?_localAliceStartTr_tac
  have h3 : ((localAliceStartTr tr a b o).at? (tr.length + 3) : Option DY.Random.ExecEntryT) = none := by at?_localAliceStartTr_tac
  have h4 : ((localAliceStartTr tr a b o).at? (tr.length + 4) : Option DY.Random.ExecEntryT) = none := by at?_localAliceStartTr_tac
  have h5 : ((localAliceStartTr tr a b o).at? (tr.length + 5) : Option DY.Random.ExecEntryT) = none := by at?_localAliceStartTr_tac
  have h6 : ((localAliceStartTr tr a b o).at? (tr.length + 6) : Option DY.Random.ExecEntryT) = none := by at?_localAliceStartTr_tac
  have h7 : ((localAliceStartTr tr a b o).at? (tr.length + 7) : Option DY.Random.ExecEntryT) = none := by at?_localAliceStartTr_tac
  have h8 : ((localAliceStartTr tr a b o).at? (tr.length + 8) : Option DY.Random.ExecEntryT) = none := by at?_localAliceStartTr_tac
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, CompTrace.RndE]

theorem getEventAt_pq_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    let tr' := localAliceStartTr tr a b o
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent tr.length = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 1) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 2) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 3) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 4) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 5) =
      some (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 6) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 7) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 8) = none := by
  dsimp only
  have h0 : ((localAliceStartTr tr a b o).at? tr.length : Option CompTrace.PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h1 : ((localAliceStartTr tr a b o).at? (tr.length + 1) : Option CompTrace.PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h2 : ((localAliceStartTr tr a b o).at? (tr.length + 2) : Option CompTrace.PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h3 : ((localAliceStartTr tr a b o).at? (tr.length + 3) : Option CompTrace.PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h4 : ((localAliceStartTr tr a b o).at? (tr.length + 4) : Option CompTrace.PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h5 : ((localAliceStartTr tr a b o).at? (tr.length + 5) : Option CompTrace.PQXDHEntry) =
      some (CompTrace.PQEvE (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys)) := by at?_localAliceStartTr_tac
  have h6 : ((localAliceStartTr tr a b o).at? (tr.length + 6) : Option CompTrace.PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h7 : ((localAliceStartTr tr a b o).at? (tr.length + 7) : Option CompTrace.PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h8 : ((localAliceStartTr tr a b o).at? (tr.length + 8) : Option CompTrace.PQXDHEntry) = none := by at?_localAliceStartTr_tac
  simp [DY.Trace.getEventAt_eq_1, h0, h1, h2, h3, h4, h5, h6, h7, h8, CompTrace.PQEvE]

theorem getEventAt_tr_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    let tr' := localAliceStartTr tr a b o
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent tr.length = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 1) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 2) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 3) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 4) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 5) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 6) =
      some (.InitSession a b (DY.DiffieHellman.dhPk (randTerm (tr.length + 2) 32)) o.spk) ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 7) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 8) = none := by
  dsimp only
  have h0 : ((localAliceStartTr tr a b o).at? tr.length : Option CompTrace.TREntry) = none := by at?_localAliceStartTr_tac
  have h1 : ((localAliceStartTr tr a b o).at? (tr.length + 1) : Option CompTrace.TREntry) = none := by at?_localAliceStartTr_tac
  have h2 : ((localAliceStartTr tr a b o).at? (tr.length + 2) : Option CompTrace.TREntry) = none := by at?_localAliceStartTr_tac
  have h3 : ((localAliceStartTr tr a b o).at? (tr.length + 3) : Option CompTrace.TREntry) = none := by at?_localAliceStartTr_tac
  have h4 : ((localAliceStartTr tr a b o).at? (tr.length + 4) : Option CompTrace.TREntry) = none := by at?_localAliceStartTr_tac
  have h5 : ((localAliceStartTr tr a b o).at? (tr.length + 5) : Option CompTrace.TREntry) = none := by at?_localAliceStartTr_tac
  have h6 : ((localAliceStartTr tr a b o).at? (tr.length + 6) : Option CompTrace.TREntry) =
      some (CompTrace.TREvE (.InitSession a b (DY.DiffieHellman.dhPk (randTerm (tr.length + 2) 32)) o.spk)) := by at?_localAliceStartTr_tac
  have h7 : ((localAliceStartTr tr a b o).at? (tr.length + 7) : Option CompTrace.TREntry) = none := by at?_localAliceStartTr_tac
  have h8 : ((localAliceStartTr tr a b o).at? (tr.length + 8) : Option CompTrace.TREntry) = none := by at?_localAliceStartTr_tac
  simp [DY.Trace.getEventAt_eq_1, h0, h1, h2, h3, h4, h5, h6, h7, h8, CompTrace.TREvE]

theorem eventIdx_isAliceDone_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    eventIdx isAliceDone tr (localAliceStartTr tr a b o) = some (tr.length + 5) := by
  unfold eventIdx; rw [newIndices_localAliceStartTr]
  obtain ⟨h0, h1, h2, h3, h4, h5, _, _, _⟩ := getEventAt_pq_localAliceStartTr tr a b o
  simp [h0, h1, h2, h3, h4, h5, isAliceDone]

theorem aliceVis_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (hb : DY.Libsignal.PQXDH.BundleHandles) :
    aliceVis tr (localAliceStartTr tr a b o) hb =
      { kind := .recv, terms := received tr ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList),
        layout := .bundle, anchor := none } ::
      rngEntry (randTerm tr.length 32) ::
      (kyberCoinEntries (randTerm (tr.length + 1) 32) ++
        [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) := by
  simp [aliceVis, aliceDraws, newRandoms_localAliceStartTr, eventIdx_isAliceDone_localAliceStartTr]

theorem exposures_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    exposures tr (localAliceStartTr tr a b o) = [] := by
  unfold exposures
  rw [newIndices_localAliceStartTr]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := getEventAt_pq_localAliceStartTr tr a b o
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := getEventAt_tr_localAliceStartTr tr a b o
  simp [pqExposureAt, trExposureAt, p0, p1, p2, p3, p4, p5, p6, p7, p8,
    t0, t1, t2, t3, t4, t5, t6, t7, t8]

theorem bind_aliceHandshake_at_local {Inv : ExecTrace → Prop} {α : Type}
    (a b : DY.Participant) (idStateIdx regIdxB : Nat) (bh : DY.Libsignal.PQXDH.BundleHandles)
    {f : DY.Libsignal.PQXDH.AliceHandshakeOut → DY.Traceful α}
    (tr : ExecTrace) (hInv : Inv tr) (habort : Inv (tr.append (CompTrace.RndE 32)))
    (hf : ∀ (ikA ikB _vkB spk spkSig pqpk pqpkSig : DY.Bytes) (opk : Option DY.Bytes) (_honest : Bool),
      CompTrace.NetMsgAt spk bh.spk tr → CompTrace.NetMsgAt spkSig bh.spkSig tr →
      CompTrace.NetMsgAt pqpk bh.pqpk tr → CompTrace.NetMsgAt pqpkSig bh.pqpkSig tr →
      ((bh.opk = none ∧ opk = none) ∨ (∃ idx o, bh.opk = some idx ∧ opk = some o ∧ CompTrace.NetMsgAt o idx tr)) →
      Inv ((f (CompTrace.aliceOut tr ikA ikB spk pqpk opk)).run ((tr.append (CompTrace.RndE 32)).append (CompTrace.RndE 32))).2.val) :
    Inv (((DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh >>= f).run tr).2.val) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake
  rw [CompTrace.run_bind_assoc_snd]; apply CompTrace.bind_getKey_at a idStateIdx .identity tr hInv; intro ikA _
  rw [CompTrace.run_bind_assoc_snd]; apply CompTrace.bind_lookupIdentity_at b regIdxB tr hInv; intro ikB vkB honest _
  rw [CompTrace.run_bind_assoc_snd]; apply CompTrace.bind_receiveMessage_at bh.spk tr hInv; intro spk hspk _
  rw [CompTrace.run_bind_assoc_snd]; apply CompTrace.bind_receiveMessage_at bh.spkSig tr hInv; intro spkSig hspkSig _
  rw [CompTrace.run_bind_assoc_snd]; apply CompTrace.bind_receiveMessage_at bh.pqpk tr hInv; intro pqpk hpq _
  rw [CompTrace.run_bind_assoc_snd]; apply CompTrace.bind_receiveMessage_at bh.pqpkSig tr hInv; intro pqpkSig hpqSig _
  rw [CompTrace.run_bind_assoc_snd]; apply CompTrace.bind_guardP_at _ tr hInv; intro _
  rw [CompTrace.run_bind_assoc_snd]; apply CompTrace.bind_guardP_at _ tr hInv; intro _
  rcases hbh : bh.opk with _ | opkIdx
  · change Inv ((((Pure.pure none : DY.Traceful (Option DY.Bytes)) >>=
      CompTrace.aliceHandshakeJp ikA ikB spk pqpk >>= f).run tr).2.val)
    rw [CompTrace.run_bind_assoc_snd, CompTrace.run_pure_bind_snd]
    exact CompTrace.bind_aliceHandshakeJp_at ikA ikB spk pqpk none tr habort fun _ _ =>
      hf ikA ikB vkB spk spkSig pqpk pqpkSig none honest hspk hspkSig hpq hpqSig (.inl ⟨hbh, rfl⟩)
  · change Inv ((((DY.Network.receiveMessage opkIdx >>= fun o =>
        (Pure.pure (some o) : DY.Traceful (Option DY.Bytes)) >>=
          CompTrace.aliceHandshakeJp ikA ikB spk pqpk) >>= f).run tr).2.val)
    rw [CompTrace.run_bind_assoc_snd]; apply CompTrace.bind_receiveMessage_at opkIdx tr hInv; intro o hopk _
    rw [CompTrace.run_bind_assoc_snd, CompTrace.run_pure_bind_snd]
    exact CompTrace.bind_aliceHandshakeJp_at ikA ikB spk pqpk (some o) tr habort fun _ _ =>
      hf ikA ikB vkB spk spkSig pqpk pqpkSig (some o) honest hspk hspkSig hpq hpqSig
        (.inr ⟨opkIdx, o, hbh, rfl, hopk⟩)

theorem aliceStart_ok_eq_localAliceStartTr {tr : ExecTrace} {a b : DY.Participant}
    {idStateIdx regIdxB : Nat} {bh : DY.Libsignal.PQXDH.BundleHandles}
    (hok : (Step.aliceStart a b idStateIdx regIdxB bh).ok tr = true) :
    ∃ ikA ikB spk spkSig pqpk pqpkSig opk,
      CompTrace.NetMsgAt spk bh.spk tr ∧ CompTrace.NetMsgAt spkSig bh.spkSig tr ∧
      CompTrace.NetMsgAt pqpk bh.pqpk tr ∧ CompTrace.NetMsgAt pqpkSig bh.pqpkSig tr ∧
      ((bh.opk = none ∧ opk = none) ∨ (∃ idx o, bh.opk = some idx ∧ opk = some o ∧ CompTrace.NetMsgAt o idx tr)) ∧
      (Step.aliceStart a b idStateIdx regIdxB bh).next tr =
        localAliceStartTr tr a b (CompTrace.aliceOut tr ikA ikB spk pqpk opk) := by
  have hnext_eq : (Step.aliceStart a b idStateIdx regIdxB bh).next tr =
      ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).2.val :=
    stepIn_next DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, bh) tr
  have hok_eq : ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).1.isSome = true :=
    (stepIn_ok DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, bh) tr).symm.trans hok
  rw [hnext_eq]
  have hP : tr.length + 7 ≤ ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).2.val.length →
      ∃ ikA ikB spk spkSig pqpk pqpkSig opk,
        CompTrace.NetMsgAt spk bh.spk tr ∧ CompTrace.NetMsgAt spkSig bh.spkSig tr ∧
        CompTrace.NetMsgAt pqpk bh.pqpk tr ∧ CompTrace.NetMsgAt pqpkSig bh.pqpkSig tr ∧
        ((bh.opk = none ∧ opk = none) ∨ (∃ idx o, bh.opk = some idx ∧ opk = some o ∧ CompTrace.NetMsgAt o idx tr)) ∧
        ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).2.val =
          localAliceStartTr tr a b (CompTrace.aliceOut tr ikA ikB spk pqpk opk) := by
    simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
      only [DY.Libsignal.Composed.aliceStart_eq_inline]
    refine bind_aliceHandshake_at_local
      (Inv := fun t => tr.length + 7 ≤ t.length →
        ∃ ikA ikB spk spkSig pqpk pqpkSig opk,
          CompTrace.NetMsgAt spk bh.spk tr ∧ CompTrace.NetMsgAt spkSig bh.spkSig tr ∧
          CompTrace.NetMsgAt pqpk bh.pqpk tr ∧ CompTrace.NetMsgAt pqpkSig bh.pqpkSig tr ∧
          ((bh.opk = none ∧ opk = none) ∨ (∃ idx o, bh.opk = some idx ∧ opk = some o ∧ CompTrace.NetMsgAt o idx tr)) ∧
          t = localAliceStartTr tr a b (CompTrace.aliceOut tr ikA ikB spk pqpk opk))
      a b idStateIdx regIdxB bh tr (fun h => by omega)
      (fun h => by simp only [length_append_entry] at h; omega) ?_
    intro ikA ikB _ spk spkSig pqpk pqpkSig opk _ hspk hspkSig hpq hpqSig hopk _
    refine ⟨ikA, ikB, spk, spkSig, pqpk, pqpkSig, opk, hspk, hspkSig, hpq, hpqSig, hopk, ?_⟩
    simp only [DY.Libsignal.TripleRatchet.traceLength,
      DY.Random.genRand_eq_1,
      DY.Network.sendMessage_eq_1,
      DY.ProtocolEvent.logEvent_eq_1,
      DY.PersistentLocalState.storeLocalState_eq_1,
      DY.PersistentGlobalState.storeGlobalState_eq_1,
      DY.appendEntry_eq_1,
      CompTrace.run_bind_fst, CompTrace.run_bind_snd, DY.Traceful.run_mk, DY.Traceful.run_pure,
      length_append_entry, Nat.add_assoc]
    rfl
  refine hP ?_
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
    only [DY.Libsignal.Composed.aliceStart_eq_inline] at hok_eq ⊢
  obtain ⟨w, hhs, _, _⟩ := run_bind_isSome hok_eq
  rw [CompTrace.run_bind_snd, hhs]
  set t_hs := ((DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh).run tr).2.val
  have hle : tr.length ≤ t_hs.length :=
    DY.Trace.length_le _ _ ((DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh).run tr).2.property
  dsimp only
  simp only [DY.Libsignal.TripleRatchet.traceLength,
    DY.Random.genRand_eq_1,
    DY.Network.sendMessage_eq_1,
    DY.ProtocolEvent.logEvent_eq_1,
    DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1,
    CompTrace.run_bind_fst, CompTrace.run_bind_snd, DY.Traceful.run_mk, DY.Traceful.run_pure, length_append_entry]
  omega

theorem runSteps_append_local : ∀ (xs ys : List Step) (tr : ExecTrace),
    runSteps (xs ++ ys) tr = runSteps ys (runSteps xs tr)
  | [], _, _ => rfl
  | _ :: xs, ys, _ => runSteps_append_local xs ys _

theorem stepsWF_split : ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
    StepsWF (ss₁ ++ ss₂) tr → StepsWF ss₁ tr ∧ StepsWF ss₂ (runSteps ss₁ tr)
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: ss₁, ss₂, _, ⟨hp, hl, hrest⟩ =>
    let ⟨h1, h2⟩ := stepsWF_split ss₁ ss₂ _ hrest
    ⟨⟨hp, hl, h1⟩, h2⟩

theorem reachable_of_stepsWF : ∀ (xs : List Step) {tr : ExecTrace},
    tr.Reachable DY.Libsignal.Composed.reachability →
    StepsWF xs tr →
    (runSteps xs tr).Reachable DY.Libsignal.Composed.reachability
  | [], _, hr, _ => hr
  | x :: xs, _, hr, ⟨hp, _, hrest⟩ =>
    reachable_of_stepsWF xs (DY.Trace.Reachable.Step x.toInput hp hr) hrest

theorem at?_append_other_eq {E E' : Type}
    [DY.ExecTraceTypes.Has E] [DY.ExecTraceTypes.Has E']
    (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E') = none)
    (j : Nat) : ((tr.append e).at? j : Option E') = (tr.at? j : Option E') := by
  by_cases hj : j < tr.length
  · exact Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt tr e hj
  · by_cases hjeq : j = tr.length
    · subst hjeq
      rw [Symbolic.Swarm.CREF.at?_append_length, hnone,
        Symbolic.Swarm.CREF.at?_ge_length tr (Nat.le_refl _)]
    · have hlen : (tr.append e).length = tr.length + 1 := length_append_entry tr e
      rw [Symbolic.Swarm.CREF.at?_ge_length (tr.append e) (by omega),
        Symbolic.Swarm.CREF.at?_ge_length tr (by omega)]

theorem at?_runSteps_invisible {E : Type} [DY.ExecTraceTypes.Has E]
    (hnone : ∀ m : DY.Bytes,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (⟨m⟩ : DY.Network.ExecEntryT) : ExecTrace.Entry) :
        Option E) = none) :
    ∀ {xs : List Step} (tr : ExecTrace),
      (∀ x ∈ xs, x.cls = .invisible) →
      ∀ j : Nat, ((runSteps xs tr).at? j : Option E) = (tr.at? j : Option E)
  | [], _, _, _ => rfl
  | x :: xs, tr, hinv, j => by
    obtain ⟨m, rfl⟩ := invisible_step_eq_network (hinv x List.mem_cons_self)
    simp only [runSteps, Symbolic.Proofs.Swarm.UA.BI.Step.next_network]
    rw [at?_runSteps_invisible hnone _ (fun y hy => hinv y (List.mem_cons_of_mem _ hy)) j,
      at?_append_other_eq tr (⟨m⟩ : DY.Network.ExecEntryT) (hnone m) j]

def NoTRState (tr : ExecTrace) : Prop :=
  ∀ j : Nat, (tr.at? j : Option CompTrace.TRStEntry) = none

theorem noTRState_nil : NoTRState (DY.Trace.nil : ExecTrace) := by
  intro j
  exact Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil
    (by simp [DY.Trace.length_eq_1])

theorem noTRState_append_other {E : Type} [DY.ExecTraceTypes.Has E]
    {tr : ExecTrace} (h : NoTRState tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option CompTrace.TRStEntry) = none) :
    NoTRState (tr.append e) :=
  fun j => (at?_append_other_eq tr e hnone j).trans (h j)

theorem noTRState_setupTrace (r : ProtocolSetup) : NoTRState (setupTrace r) := by
  have hgen (n : Nat) : CompTrace.Preserves NoTRState (DY.Random.genRand n) :=
    fun tr h => (genRand_run n tr).2 ▸ noTRState_append_other h (CompTrace.RndE n) rfl
  have hsend (m : DY.Bytes) : CompTrace.Preserves NoTRState (DY.Network.sendMessage m) :=
    fun tr h => (sendMessage_run m tr).2 ▸ noTRState_append_other h (CompTrace.NetE m) rfl
  have hlog (ev : DY.Libsignal.PQXDH.PQXDHEvent) : CompTrace.Preserves NoTRState (DY.ProtocolEvent.logEvent ev) :=
    fun tr h => (logEvent_pq_run ev tr).2 ▸ noTRState_append_other h (CompTrace.PQEvE ev) rfl
  have hst (me : Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :
      CompTrace.Preserves NoTRState (DY.PersistentLocalState.storeLocalState me st) :=
    fun tr h => (storeLocalState_pq_run me st tr).2 ▸ noTRState_append_other h (CompTrace.PQStE me st) rfl
  have hgk (p : Participant) (idx : Nat) (k : DY.Libsignal.PQXDH.KeyKind) :
      CompTrace.Preserves NoTRState (DY.Libsignal.PQXDH.getKey p idx k) := by
    unfold DY.Libsignal.PQXDH.getKey
    exact CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_pq p idx) fun _ =>
      CompTrace.Preserves.bind (CompTrace.Preserves.guardP _) fun _ => CompTrace.Preserves.pure _
  have hreg (p : Participant) : CompTrace.Preserves NoTRState (DY.Libsignal.PQXDH.registerIdentity p) := by
    unfold DY.Libsignal.PQXDH.registerIdentity
    exact CompTrace.Preserves.bind (CompTrace.Preserves.requireTracePredicate _) fun _ =>
      CompTrace.Preserves.bind (hgen 32) fun _ =>
      CompTrace.Preserves.bind (hlog _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ => hst p _
  have hspk (b : Participant) (idS : Nat) : CompTrace.Preserves NoTRState (DY.Libsignal.PQXDH.genSignedPrekey b idS) := by
    unfold DY.Libsignal.PQXDH.genSignedPrekey
    exact CompTrace.Preserves.bind (hgk b idS .identity) fun _ =>
      CompTrace.Preserves.bind (hgen 32) fun _ =>
      CompTrace.Preserves.bind (hgen 64) fun _ =>
      CompTrace.Preserves.bind (hlog _) fun _ =>
      CompTrace.Preserves.bind (hst b _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ => CompTrace.Preserves.pure _
  have hpq (b : Participant) (idS : Nat) : CompTrace.Preserves NoTRState (DY.Libsignal.PQXDH.genPQPrekey b idS) := by
    unfold DY.Libsignal.PQXDH.genPQPrekey
    exact CompTrace.Preserves.bind (hgk b idS .identity) fun _ =>
      CompTrace.Preserves.bind (hgen 64) fun _ =>
      CompTrace.Preserves.bind (hgen 64) fun _ =>
      CompTrace.Preserves.bind (hlog _) fun _ =>
      CompTrace.Preserves.bind (hst b _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ => CompTrace.Preserves.pure _
  have hopk (b : Participant) : CompTrace.Preserves NoTRState (DY.Libsignal.PQXDH.genOneTimePrekey b) := by
    unfold DY.Libsignal.PQXDH.genOneTimePrekey
    exact CompTrace.Preserves.bind (hgen 32) fun _ =>
      CompTrace.Preserves.bind (hlog _) fun _ =>
      CompTrace.Preserves.bind (hst b _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ => CompTrace.Preserves.pure _
  have hact : CompTrace.Preserves NoTRState (setupAct r.alice r.bob r.withOpk) := by
    unfold setupAct
    refine CompTrace.Preserves.bind (hreg r.alice) fun _ => ?_
    refine CompTrace.Preserves.bind (hreg r.bob) fun hB => ?_
    refine CompTrace.Preserves.bind (hspk r.bob hB) fun _ => ?_
    refine CompTrace.Preserves.bind (hpq r.bob hB) fun _ => ?_
    cases r.withOpk
    · exact CompTrace.Preserves.pure ()
    · simp only [↓reduceIte]
      exact CompTrace.Preserves.bind (hopk r.bob) fun _ => CompTrace.Preserves.pure ()
  exact hact DY.Trace.nil noTRState_nil

theorem at?_trSt_localAliceStartTr_of_noTRState {tr : ExecTrace} (htr : NoTRState tr)
    (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (j : Nat) :
    ((localAliceStartTr tr a b o).at? j : Option CompTrace.TRStEntry) =
      if j = tr.length + 8 then some (CompTrace.TRStE a (localAliceStartState tr b o)) else none := by
  by_cases hj : j = tr.length + 8
  · subst hj; simp only [↓reduceIte]; at?_localAliceStartTr_tac
  · simp only [hj, ↓reduceIte]
    by_cases hlt : j < tr.length + 8
    · dsimp only [localAliceStartTr]
      rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
        at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl,
        at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl,
        at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, htr j]
    · rw [Symbolic.Swarm.CREF.at?_ge_length _ (by dsimp only [localAliceStartTr]; simp only [length_append_entry]; omega)]

def NoCompOrBreak (tr : ExecTrace) : Prop :=
  ∀ j ev, (tr.at? j : Option CompTrace.PQXDHEntry) = some (CompTrace.PQEvE ev) →
    (∀ b ik, ev ≠ .CompromisedIK b ik) ∧ ev ≠ .BrokenDH

theorem noCompOrBreak_nil : NoCompOrBreak (DY.Trace.nil : ExecTrace) := by
  intro j ev h
  rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil
    (by simp [DY.Trace.length_eq_1])] at h
  cases h

theorem noCompOrBreak_append_other {E : Type} [DY.ExecTraceTypes.Has E]
    {tr : ExecTrace} (h : NoCompOrBreak tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option CompTrace.PQXDHEntry) = none) :
    NoCompOrBreak (tr.append e) := by
  intro j ev hat
  rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
  · exact h j ev h0
  · rw [hnone] at hp; cases hp

theorem noCompOrBreak_append_pqEv {tr : ExecTrace} (h : NoCompOrBreak tr)
    (ev₀ : DY.Libsignal.PQXDH.PQXDHEvent)
    (h₀ : (∀ b ik, ev₀ ≠ .CompromisedIK b ik) ∧ ev₀ ≠ .BrokenDH) :
    NoCompOrBreak (tr.append (CompTrace.PQEvE ev₀)) := by
  intro j ev hat
  rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
  · exact h j ev h0
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
    cases hp; exact h₀

theorem noCompOrBreak_setupTrace (r : ProtocolSetup) : NoCompOrBreak (setupTrace r) := by
  have hgen (n : Nat) : CompTrace.Preserves NoCompOrBreak (DY.Random.genRand n) :=
    fun tr h => (genRand_run n tr).2 ▸ noCompOrBreak_append_other h (CompTrace.RndE n) rfl
  have hsend (m : DY.Bytes) : CompTrace.Preserves NoCompOrBreak (DY.Network.sendMessage m) :=
    fun tr h => (sendMessage_run m tr).2 ▸ noCompOrBreak_append_other h (CompTrace.NetE m) rfl
  have hst (me : Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :
      CompTrace.Preserves NoCompOrBreak (DY.PersistentLocalState.storeLocalState me st) :=
    fun tr h => (storeLocalState_pq_run me st tr).2 ▸ noCompOrBreak_append_other h (CompTrace.PQStE me st) rfl
  have hlog (ev : DY.Libsignal.PQXDH.PQXDHEvent) (hev : (∀ b ik, ev ≠ .CompromisedIK b ik) ∧ ev ≠ .BrokenDH) :
      CompTrace.Preserves NoCompOrBreak (DY.ProtocolEvent.logEvent ev) :=
    fun tr h => (logEvent_pq_run ev tr).2 ▸ noCompOrBreak_append_pqEv h ev hev
  have hgk (p : Participant) (idx : Nat) (k : DY.Libsignal.PQXDH.KeyKind) :
      CompTrace.Preserves NoCompOrBreak (DY.Libsignal.PQXDH.getKey p idx k) := by
    unfold DY.Libsignal.PQXDH.getKey
    exact CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_pq p idx) fun _ =>
      CompTrace.Preserves.bind (CompTrace.Preserves.guardP _) fun _ => CompTrace.Preserves.pure _
  have hreg (p : Participant) : CompTrace.Preserves NoCompOrBreak (DY.Libsignal.PQXDH.registerIdentity p) := by
    unfold DY.Libsignal.PQXDH.registerIdentity
    exact CompTrace.Preserves.bind (CompTrace.Preserves.requireTracePredicate _) fun _ =>
      CompTrace.Preserves.bind (hgen 32) fun _ =>
      CompTrace.Preserves.bind (hlog _ ⟨(fun _ _ h => nomatch h), (fun h => nomatch h)⟩) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ => hst p _
  have hspk (b : Participant) (idS : Nat) : CompTrace.Preserves NoCompOrBreak (DY.Libsignal.PQXDH.genSignedPrekey b idS) := by
    unfold DY.Libsignal.PQXDH.genSignedPrekey
    exact CompTrace.Preserves.bind (hgk b idS .identity) fun _ =>
      CompTrace.Preserves.bind (hgen 32) fun _ =>
      CompTrace.Preserves.bind (hgen 64) fun _ =>
      CompTrace.Preserves.bind (hlog _ ⟨(fun _ _ h => nomatch h), (fun h => nomatch h)⟩) fun _ =>
      CompTrace.Preserves.bind (hst b _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ => CompTrace.Preserves.pure _
  have hpq (b : Participant) (idS : Nat) : CompTrace.Preserves NoCompOrBreak (DY.Libsignal.PQXDH.genPQPrekey b idS) := by
    unfold DY.Libsignal.PQXDH.genPQPrekey
    exact CompTrace.Preserves.bind (hgk b idS .identity) fun _ =>
      CompTrace.Preserves.bind (hgen 64) fun _ =>
      CompTrace.Preserves.bind (hgen 64) fun _ =>
      CompTrace.Preserves.bind (hlog _ ⟨(fun _ _ h => nomatch h), (fun h => nomatch h)⟩) fun _ =>
      CompTrace.Preserves.bind (hst b _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ => CompTrace.Preserves.pure _
  have hopk (b : Participant) : CompTrace.Preserves NoCompOrBreak (DY.Libsignal.PQXDH.genOneTimePrekey b) := by
    unfold DY.Libsignal.PQXDH.genOneTimePrekey
    exact CompTrace.Preserves.bind (hgen 32) fun _ =>
      CompTrace.Preserves.bind (hlog _ ⟨(fun _ _ h => nomatch h), (fun h => nomatch h)⟩) fun _ =>
      CompTrace.Preserves.bind (hst b _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ => CompTrace.Preserves.pure _
  have hact : CompTrace.Preserves NoCompOrBreak (setupAct r.alice r.bob r.withOpk) := by
    unfold setupAct
    refine CompTrace.Preserves.bind (hreg r.alice) fun _ => ?_
    refine CompTrace.Preserves.bind (hreg r.bob) fun hB => ?_
    refine CompTrace.Preserves.bind (hspk r.bob hB) fun _ => ?_
    refine CompTrace.Preserves.bind (hpq r.bob hB) fun _ => ?_
    cases r.withOpk
    · exact CompTrace.Preserves.pure ()
    · simp only [↓reduceIte]
      exact CompTrace.Preserves.bind (hopk r.bob) fun _ => CompTrace.Preserves.pure ()
  exact hact DY.Trace.nil noCompOrBreak_nil

theorem getMessageSentAt_of_netMsgAt {tr : ExecTrace} {idx : Nat} {m : DY.Bytes}
    (h : CompTrace.NetMsgAt m idx tr) : tr.getMessageSentAt idx = some m := by
  rw [DY.Trace.getMessageSentAt_eq_1]
  unfold CompTrace.NetMsgAt at h
  simp [h]

theorem at?_pqSt_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (j : Nat) :
    ((localAliceStartTr tr a b o).at? j : Option CompTrace.PQXDHEntry) =
      ((localAliceStartTr tr a b o).at? j : Option CompTrace.PQXDHEntry) ∧
    ((localAliceStartTr tr a b o).at? j : Option CompTrace.PQXDHStEntry) =
      (tr.at? j : Option CompTrace.PQXDHStEntry) := by
  refine ⟨rfl, ?_⟩
  dsimp only [localAliceStartTr]
  rw [at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl,
    at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl,
    at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl]

theorem pqEv_before_localAliceStartTr
    {tr₀ tr₁ : ExecTrace} {pre : List Step}
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre tr₀)
    (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    {ev : DY.Libsignal.PQXDH.PQXDHEvent} {k : Nat}
    (hev : (localAliceStartTr tr₁ a b o).EventLoggedAt ev k)
    (hne : ∀ a' b' ikA' ikB' spk' pq' opk' ek' ct' keys',
      ev ≠ .AliceDone a' b' ikA' ikB' spk' pq' opk' ek' ct' keys') :
    k < tr₀.length ∧ k < tr₁.length := by
  rw [DY.Trace.EventLoggedAt_eq_1] at hev
  have hk_lt_tr₂ : k < (localAliceStartTr tr₁ a b o).length :=
    Nat.lt_of_not_ge fun hge => by
      rw [Symbolic.Swarm.CREF.at?_ge_length _ hge] at hev; cases hev
  have hlen₂ : (localAliceStartTr tr₁ a b o).length = tr₁.length + 9 := by
    dsimp only [localAliceStartTr]; simp only [length_append_entry]
  have hk_lt_tr₁ : k < tr₁.length := by
    by_contra hge₁
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := getEventAt_pq_localAliceStartTr tr₁ a b o
    simp only [DY.Trace.getEventAt_eq_1] at p0 p1 p2 p3 p4 p5 p6 p7 p8
    have hd : k = tr₁.length ∨ k = tr₁.length + 1 ∨ k = tr₁.length + 2 ∨ k = tr₁.length + 3 ∨
        k = tr₁.length + 4 ∨ k = tr₁.length + 5 ∨ k = tr₁.length + 6 ∨ k = tr₁.length + 7 ∨
        k = tr₁.length + 8 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hev] at p0; cases p0
    · rw [hev] at p1; cases p1
    · rw [hev] at p2; cases p2
    · rw [hev] at p3; cases p3
    · rw [hev] at p4; cases p4
    · rw [hev] at p5; injection p5 with hp5; exact hne _ _ _ _ _ _ _ _ _ _ hp5
    · rw [hev] at p6; cases p6
    · rw [hev] at p7; cases p7
    · rw [hev] at p8; cases p8
  have hat₁ : (tr₁.at? k : Option CompTrace.PQXDHEntry) = some (CompTrace.PQEvE ev) := by
    dsimp only [localAliceStartTr] at hev
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by omega)] at hev
    exact hev
  have hat₀ : (tr₀.at? k : Option CompTrace.PQXDHEntry) = some (CompTrace.PQEvE ev) := by
    rw [htr₁, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv k] at hat₁
    exact hat₁
  have hk_lt_tr₀ : k < tr₀.length :=
    Nat.lt_of_not_ge fun hge => by
      rw [Symbolic.Swarm.CREF.at?_ge_length tr₀ hge] at hat₀; cases hat₀
  exact ⟨hk_lt_tr₀, hk_lt_tr₁⟩

theorem randAt_before_localAliceStartTr
    {tr₀ tr₁ : ExecTrace} {pre : List Step}
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre tr₀)
    (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    {idx sz : Nat} (hlt₁ : idx < tr₁.length)
    (hr : Symbolic.Swarm.COMPOSED.CompInv.RandAt (localAliceStartTr tr₁ a b o) idx sz) :
    Symbolic.Swarm.COMPOSED.CompInv.RandAt tr₀ idx sz := by
  unfold Symbolic.Swarm.COMPOSED.CompInv.RandAt at hr ⊢
  dsimp only [localAliceStartTr] at hr
  rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by omega)] at hr
  rw [htr₁, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv idx] at hr
  exact hr

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
