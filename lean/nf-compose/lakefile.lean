import Lake
open Lake DSL

package nfcompose where
  extraDepTargets := #[`pinSha, `compose0RuntimeSources]

/- Pin check. The bytes are the contracts copy of MST-NF@4432a34
   MSTNecessityExecModelMWE.lean. sha256 is the digest in SOURCE_PIN.md. -/
target pinSha pkg : Unit := do
  let source := pkg.dir / "pinned" / "MSTNecessityExecModelMWE.lean"
  let digest ← IO.Process.output { cmd := "shasum", args := #["-a", "256", source.toString] }
  unless digest.exitCode == 0 do
    error s!"nfcompose_pin_sha_failed: {digest.stderr}"
  let expected := "3949bccb8b940250c130f4a1ee7dc16af237d46200fd90b9fb8607663ffb0758"
  unless digest.stdout.startsWith expected do
    error s!"nfcompose_pin_mismatch: {digest.stdout}"
  let closureSource := pkg.dir / "pinned" / "Closure.lean"
  let closureDigest ← IO.Process.output { cmd := "shasum", args := #["-a", "256", closureSource.toString] }
  unless closureDigest.exitCode == 0 &&
      closureDigest.stdout.startsWith "7f049cabc555b161f34b3a2da5f12721789326a09f5cabb24bbc366e5dd244d1" do
    error s!"nfcompose_closure_pin_mismatch: {closureDigest.stdout}"
  let semiringSource := pkg.dir / "pinned" / "Semiring.lean"
  let semiringDigest ← IO.Process.output { cmd := "shasum", args := #["-a", "256", semiringSource.toString] }
  unless semiringDigest.exitCode == 0 &&
      semiringDigest.stdout.startsWith "1b6b6f548fec7edda176bff33c380c9dd8ccc543c4528382b864bc5c78d33458" do
    error s!"nfcompose_semiring_pin_mismatch: {semiringDigest.stdout}"
  return BuildJob.pure ()

/- Exact pinned runtime bytes for Compose0.RuntimeBinding's Lib.Hyper.check witness
   (same byte-exact OrderedMap.rsd and Hyper.rsd E11 as compose0/lakefile.lean,
   checked via sha256 without compose0's unrelated seal/rsd targets). -/
target compose0RuntimeSources pkg : Unit := do
  let dest := pkg.buildDir / "compose0-runtime-src"
  IO.FS.createDirAll dest
  for (name, expected) in #[
      ("OrderedMap", "92b18c786954d463b1b8309ccf2de58b231e63e7e9dc70bf9f3f7dd8afe29765"),
      ("Hyper", "84de20a0935b9735ac2ef839cdb64a49b7c327e16d00ec02eba49cb894100e70")] do
    let source := pkg.dir / ".." / ".." / "lib" / (name ++ ".rsd")
    let digest ← IO.Process.output { cmd := "shasum", args := #["-a", "256", source.toString] }
    unless digest.exitCode == 0 && digest.stdout.startsWith expected do
      error s!"nfcompose_runtime_source_mismatch: {name}: {digest.stdout}"
    let bytes ← IO.FS.readBinFile source
    let outputFile := dest / (name ++ ".lean")
    let changed ← if ← outputFile.pathExists then do
        pure ((← IO.FS.readBinFile outputFile).data != bytes.data)
      else pure true
    if changed then IO.FS.writeBinFile outputFile bytes
  return BuildJob.pure ()

lean_lib pinned where
  srcDir := "pinned"
  roots := #[`MSTNecessityExecModelMWE, `Closure, `Semiring]

/- Existing StepExecModel and the tagged-sum theorem. Read, not copied. -/
lean_lib algorithms where
  srcDir := "../hyper"
  roots := #[`algorithms.ResiduaRCCStepExecModel,
    `algorithms.ResiduaRCCFormalCore,
    `algorithms.ResiduaConfluxMSTNFComposition]

lean_lib Round2 where
  srcDir := "../hyper"
  roots := #[`Round2.Iteration, `Round2.Hypergraph, `Round2.Delta,
    `Round2.DemandBatch, `Round2.Certificate, `Round2.Semiring,
    `Round2.FiniteHeight, `Round2.GeneralJoinTree, `Round2.HyperExamples,
    `Round2.BooleanSemiring, `Round2.MSTNF, `Round2.AdmissionGraph,
    `Round2.RCCBridge, `Round2.MSTNFWitnesses, `Round2.Authority,
    `Round2.Schedule]

lean_lib incrSlice where
  srcDir := "../../quench/lean"
  roots := #[`incr.Engine, `incr.ImageScoped, `incr.Bind, `incr.Defunctionalized,
    `incr.Flat, `incr.RefinementClosure, `incr.AbstractConsumer,
    `incr.AbstractFixtures, `incr.Bounded, `incr.CarrierFixtures,
    `incr.BoundedFixtures, `rcic.ScmEvalFuelMono, `Residua.SlotSemanticsCore,
    `Quench.SHA256]

lean_lib Compose0PinnedRuntime where
  srcDir := ".lake/build/compose0-runtime-src"
  roots := #[`OrderedMap, `Hyper]

lean_lib Compose0Slice where
  srcDir := "../compose0"
  moreLeanArgs := #["-DmaxRecDepth=2048"]
  roots := #[`Compose0.Boundary, `Compose0.Network, `Compose0.Specialization,
    `Compose0.Relations, `Compose0.CheckerNF, `Compose0.Semantics,
    `Compose0.Locality, `Compose0.Acceptance, `Compose0.RuntimeProbe,
    `Compose0.RuntimeBinding, `Compose0.RuntimeAcceptance]

@[default_target]
lean_lib NfCompose where
  roots := #[`NfCompose.Basic, `NfCompose.Bridge, `NfCompose.Capabilities,
    `NfCompose.IncrEntry, `NfCompose.Compose0Entry, `NfCompose.RccEntry,
    `NfCompose.Layer0Axioms, `NfCompose.Sum,
    `NfCompose.Seq, `NfCompose.Prod, `NfCompose.AtMostOne,
    `NfCompose.Dispatch, `NfCompose.Axioms, `NfCompose.Hop, `NfCompose.Rec,
    `NfCompose.HopCompose, `NfCompose.RelationalHop, `NfCompose.Observation,
    `NfCompose.ForwardBackward, `NfCompose.RuntimeRefinement,
    `NfCompose.HyperRefinement, `NfCompose.ObservationHop, `NfCompose.ObservationRuntime, `NfCompose.Round1Axioms,
    `NfCompose.IndexedRun, `NfCompose.NamedPassage, `NfCompose.IndexedRelationalHop,
    `NfCompose.ModelRunPassage, `NfCompose.IndexedW5Shape, `NfCompose.IndexedLegacy,
    `NfCompose.Round2Axioms]
