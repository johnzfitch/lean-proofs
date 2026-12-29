/-
Checks the axioms behind every theorem of the libraries in this folder. Run it with
`lake env lean Axioms.lean`. It fails if a theorem depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. To see the axioms of a
single theorem, add for example `#print axioms GroundState.fidelity_order` at the end.
-/
import Lean
import MayerWobble
import RotationDilationShear
import ReadingTheResidual
import RotationsNotOrientation
import EntropyStratified
import Eliminability
import GroundState
import RecencyOperator
import EichlerKernel
import NAKFractions
import AstroidTower
import EiconalAlgebra
import RotationSeparation
import ShadowTokens
import ScopedMemory
import MeasureDeformation
import Substrate
import HouseholderSeam
import GindikinRank
import WeightFourDatum
import ContextShadow
import RecencyTransport
import CommunicationTransport
import CompletionMachine
import MockEnding
import ThreeModels
import F4Rigidity
import JackFunctions
import ClassicalFoundations
import AlbertCarrier
import HarmonicCompletion
import Albert27
import GibbsChart
import AlbertModules
import BareCubic
import KernelCertificates
import TwoApparatuses
import AtlasMapping
import AlbertPairChannels
import TripleCoincidence
import ScalarResidue
import ShadowLine
import AlbertEdgeTransport
import VolumeGap
import LimitCircle

open Lean Elab Command

/-- The libraries of this project. -/
def libraries : List Name :=
  [`MayerWobble, `RotationDilationShear, `ReadingTheResidual, `RotationsNotOrientation,
    `EntropyStratified, `Eliminability, `GroundState, `RecencyOperator, `EichlerKernel,
    `NAKFractions, `AstroidTower, `EiconalAlgebra, `RotationSeparation, `ShadowTokens,
    `ScopedMemory, `MeasureDeformation, `Substrate, `HouseholderSeam, `GindikinRank,
    `WeightFourDatum, `ContextShadow, `RecencyTransport, `CommunicationTransport,
    `CompletionMachine, `MockEnding, `ThreeModels, `F4Rigidity, `JackFunctions,
    `ClassicalFoundations, `AlbertCarrier, `HarmonicCompletion, `Albert27, `GibbsChart,
    `AlbertModules, `BareCubic, `KernelCertificates, `TwoApparatuses, `AtlasMapping,
    `AlbertPairChannels, `TripleCoincidence, `ScalarResidue, `ShadowLine,
    `AlbertEdgeTransport, `VolumeGap, `LimitCircle]

run_cmd do
  let env ← getEnv
  let mut used : NameSet := {}
  for lib in libraries do
    let mut theorems : Nat := 0
    for (module, data) in env.header.moduleNames.zip env.header.moduleData do
      unless module.getRoot == lib do continue
      for name in data.constNames do
        let some info := env.find? name | throwError "{name} is not in the environment"
        if info.isTheorem && !name.isInternalDetail then theorems := theorems + 1
        for ax in ← collectAxioms name do
          used := used.insert ax
          unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
            throwError "{name} depends on the axiom {ax}"
    if theorems == 0 then throwError "no theorem found in {lib}"
    logInfo m!"{lib}: {theorems} theorems"
  logInfo m!"Axioms: {used.toList}"
