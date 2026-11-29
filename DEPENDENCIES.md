# Full dependency graph

Every active planned endpoint and its immediate dependencies. [Exact proof suppliers and verification](proof-graph.json).

```mermaid
graph TD
  BinaryWreathCoordinates["BinaryWreathCoordinates"]
  RootSwapOrbitSum["RootSwapOrbitSum"]
  BinaryWreathCoordinates --> RootSwapOrbitSum
  WreathCommutatorSum["WreathCommutatorSum"]
  WreathGeneratedAlgebra["WreathGeneratedAlgebra"]
  RootSwapOrbitSum --> WreathGeneratedAlgebra
  WreathNormalFormMap["WreathNormalFormMap"]
  RootSwapOrbitSum --> WreathNormalFormMap
  WreathConjugacyClassSum["WreathConjugacyClassSum"]
  BinaryWreathTower["BinaryWreathTower"]
  InductionFiniteOrbitBasis["InductionFiniteOrbitBasis"]
  CentralityCubicRelationAndCoefficients["CentralityCubicRelationAndCoefficients"]
  SwapSummandConjugation --> CentralityCubicRelationAndCoefficients
  SquareExpansionAndConjugationFibres --> CentralityCubicRelationAndCoefficients
  WreathNormalFormMap --> CentralityCubicRelationAndCoefficients
  WreathCommutatorSum --> CentralityCubicRelationAndCoefficients
  WreathConjugacyClassSum --> CentralityCubicRelationAndCoefficients
  SwapSummandConjugation["SwapSummandConjugation"]
  RootSwapOrbitSum --> SwapSummandConjugation
  SquareExpansionAndConjugationFibres["SquareExpansionAndConjugationFibres"]
  RootSwapOrbitSum --> SquareExpansionAndConjugationFibres
  WreathConjugacyClassSum --> SquareExpansionAndConjugationFibres
  CubicCoefficientCount["CubicCoefficientCount"]
  SquareExpansionAndConjugationFibres --> CubicCoefficientCount
  RootSwapOrbitSum --> CubicCoefficientCount
  WreathCommutatorSum --> CubicCoefficientCount
  ClassSumAnnihilators["ClassSumAnnihilators"]
  InverseClassSumProduct --> ClassSumAnnihilators
  WreathConjugacyClassSum --> ClassSumAnnihilators
  InverseClassSumProduct["InverseClassSumProduct"]
  WreathConjugacyClassSum --> InverseClassSumProduct
  ExactNormalFormKernel["ExactNormalFormKernel"]
  CentralityCubicRelationAndCoefficients --> ExactNormalFormKernel
  ClassSumAnnihilators --> ExactNormalFormKernel
  ScalarTorsionKernelWitness --> ExactNormalFormKernel
  WreathNormalFormMap --> ExactNormalFormKernel
  WreathGeneratedAlgebra --> ExactNormalFormKernel
  WreathConjugacyClassSum --> ExactNormalFormKernel
  ScalarTorsionKernelWitness["ScalarTorsionKernelWitness"]
  CentralityCubicRelationAndCoefficients --> ScalarTorsionKernelWitness
  WreathNormalFormMap --> ScalarTorsionKernelWitness
  WreathConjugacyClassSum --> ScalarTorsionKernelWitness
  CentralPolynomialEvaluation["CentralPolynomialEvaluation"]
  CentralityCubicRelationAndCoefficients --> CentralPolynomialEvaluation
  RootSwapOrbitSum --> CentralPolynomialEvaluation
  WreathCommutatorSum --> CentralPolynomialEvaluation
  PresentationAndExactModularObstruction["PresentationAndExactModularObstruction"]
  ExactNormalFormKernel --> PresentationAndExactModularObstruction
  CentralPolynomialEvaluation --> PresentationAndExactModularObstruction
  CentralMonicDivision --> PresentationAndExactModularObstruction
  WreathGeneratedAlgebra --> PresentationAndExactModularObstruction
  WreathConjugacyClassSum --> PresentationAndExactModularObstruction
  WreathCommutatorSum --> PresentationAndExactModularObstruction
  CentralMonicDivision["CentralMonicDivision"]
  CentralPolynomialEvaluation --> CentralMonicDivision
  WreathCommutatorSum --> CentralMonicDivision
  PowersIntegralAndFieldCoefficients["PowersIntegralAndFieldCoefficients"]
  CentralityCubicRelationAndCoefficients --> PowersIntegralAndFieldCoefficients
  PresentationAndExactModularObstruction --> PowersIntegralAndFieldCoefficients
  ScalarTorsionKernelWitness --> PowersIntegralAndFieldCoefficients
  FreeRootSwapOrbit --> PowersIntegralAndFieldCoefficients
  BinaryWreathTower --> PowersIntegralAndFieldCoefficients
  RootSwapOrbitSum --> PowersIntegralAndFieldCoefficients
  WreathCommutatorSum --> PowersIntegralAndFieldCoefficients
  WreathGeneratedAlgebra --> PowersIntegralAndFieldCoefficients
  FreeRootSwapOrbit["FreeRootSwapOrbit"]
  RootSwapOrbitSum --> FreeRootSwapOrbit
  BinaryWreathTower --> FreeRootSwapOrbit
  WreathGeneratedAlgebra --> FreeRootSwapOrbit
  TrivialGroupBoundary["TrivialGroupBoundary"]
  RootSwapOrbitSum --> TrivialGroupBoundary
  WreathGeneratedAlgebra --> TrivialGroupBoundary
  BinaryWreathTower --> TrivialGroupBoundary
  WreathGeneratorDiagramRealization["WreathGeneratorDiagramRealization"]
  FreeRootSwapOrbit --> WreathGeneratorDiagramRealization
  RootSwapOrbitSum --> WreathGeneratorDiagramRealization
  InductionFiniteOrbitBasis --> WreathGeneratorDiagramRealization
  RightMultiplicationAntihomomorphism["RightMultiplicationAntihomomorphism"]
```
