# English–Lean statement review

Native Step 3 completed for all **24 statements** supporting the one-step wreath-algebra problem, with **72 matching accept decisions** from three independent GPT-6.1 Sol/high reviewers per statement.

The exact English source is the [pinned article](https://raw.githubusercontent.com/Alphabeta-Math/wreath-one-step-presentation-lean/a8b0f80b5ff6f2b396350995639dec4b47042dcb/english/wreath-one-step-presentation.pdf). The [machine-readable index](evidence/translation-review-index.json) binds each accepted translation to its three review files and their SHA-256 hashes. The [model invocation snapshot](evidence/step3-reviewer-model-invocations.jsonl) records the actual reviewer model selections.

**Checkpoint scope:** these are statement and definition reviews. Step 4 proof authoring, Lean compilation, allowed-axiom checks and final proof-graph verification remain pending at this checkpoint.

One earlier reviewer returned an invalid JSON shape. The native driver stopped, preserved that response, and accepted the affected statement only after a fresh translation and three valid independent reviews. The malformed response is excluded from the 72 decisions above.

| Statement | Independent review 1 | Independent review 2 | Independent review 3 |
|---|---|---|---|
| BinaryWreathCoordinates | [accept](evidence/reviewer-1-b28bf9dd-9aa9-4681-b14e-3a0725add878.json) | [accept](evidence/reviewer-2-21abdbcc-06b6-49e5-87a0-0bd6cfdad045.json) | [accept](evidence/reviewer-3-c4417f89-a7b5-4a7d-8889-e227673917cc.json) |
| RootSwapOrbitSum | [accept](evidence/reviewer-1-a0c4ded3-c16d-4508-9fc8-e7eca86192f0.json) | [accept](evidence/reviewer-2-c1560e96-1c0d-4771-97da-11051b577de0.json) | [accept](evidence/reviewer-3-72e2a53d-5e81-4544-9408-4e5960fe43ed.json) |
| WreathCommutatorSum | [accept](evidence/reviewer-1-feb9cf7a-577f-467d-87ca-d74d6ec6b9cf.json) | [accept](evidence/reviewer-2-52336922-1522-47be-90d5-f30155e607e9.json) | [accept](evidence/reviewer-3-2db6840e-98e4-4ece-ba35-720541477c1c.json) |
| WreathGeneratedAlgebra | [accept](evidence/reviewer-1-2aa6106f-b345-48d2-8b13-0669b9e2ea55.json) | [accept](evidence/reviewer-2-b7cecda9-e274-4d6d-bf3c-5ae1a412da37.json) | [accept](evidence/reviewer-3-7507d34c-b1cc-45b2-a90d-6c4e3743e1bd.json) |
| WreathNormalFormMap | [accept](evidence/reviewer-1-d2ef6880-cb76-4495-b4c9-f34794882b50.json) | [accept](evidence/reviewer-2-e04994ed-7e12-4fa8-9f85-ef1453e12995.json) | [accept](evidence/reviewer-3-1903d673-a783-40b3-a20e-76e7e3158679.json) |
| WreathConjugacyClassSum | [accept](evidence/reviewer-1-30100ccc-188b-49fb-b160-d4ea56c8c497.json) | [accept](evidence/reviewer-2-b9a4face-99e0-4268-9187-93f26d3394e2.json) | [accept](evidence/reviewer-3-69d640b5-6602-4680-9f00-6f0db4accbec.json) |
| BinaryWreathTower | [accept](evidence/reviewer-1-d6b1296b-20cf-475f-94d9-60063f09da75.json) | [accept](evidence/reviewer-2-05786a77-6918-4ef8-916d-6fc0ea4573a3.json) | [accept](evidence/reviewer-3-d06abd06-c18b-4f83-baf1-aa02389ea9dc.json) |
| InductionFiniteOrbitBasis | [accept](evidence/reviewer-1-3ad663ef-1dd7-46a4-9f31-e96fbb3eb900.json) | [accept](evidence/reviewer-2-c5968f4c-4981-4fac-acb5-6adbec38fcfe.json) | [accept](evidence/reviewer-3-e493fa82-1c4e-4393-bfee-63880e10e8b7.json) |
| CentralityCubicRelationAndCoefficients | [accept](evidence/reviewer-1-f3d50478-736c-434c-954d-f76d7f6faf88.json) | [accept](evidence/reviewer-2-6d0ac229-cadc-4928-b533-275c9f41869f.json) | [accept](evidence/reviewer-3-35809c25-6876-4395-8fc9-bf7e949a9a1b.json) |
| SwapSummandConjugation | [accept](evidence/reviewer-1-142def25-0794-4ce3-85e2-189b3e079188.json) | [accept](evidence/reviewer-2-8e7376b4-264f-4ae4-a912-07e8ee56171d.json) | [accept](evidence/reviewer-3-44dfaa00-9331-4091-aef4-1a84e2d0f7bd.json) |
| SquareExpansionAndConjugationFibres | [accept](evidence/reviewer-1-4aa6044c-49b1-4c13-9985-ace377c9a990.json) | [accept](evidence/reviewer-2-a25043d0-2761-4f5f-a306-23be72a80bca.json) | [accept](evidence/reviewer-3-0ff41a72-ab73-41e8-a346-449d2b3dcd4b.json) |
| CubicCoefficientCount | [accept](evidence/reviewer-1-c07b9571-cb24-4ef0-905a-39b4b3f31ce5.json) | [accept](evidence/reviewer-2-7ffd21e9-e0a3-42a6-903a-311f720843c7.json) | [accept](evidence/reviewer-3-94f49f1e-3efa-4bfa-a3ca-3f8d49c12879.json) |
| ClassSumAnnihilators | [accept](evidence/reviewer-1-ed16e2ab-aff7-4cad-a205-343f9a45906e.json) | [accept](evidence/reviewer-2-e5272a25-a78c-4c74-bb27-1a5a24d819bd.json) | [accept](evidence/reviewer-3-42e585f9-ffdd-497b-8624-c5b63b50979e.json) |
| InverseClassSumProduct | [accept](evidence/reviewer-1-7e4bb246-1ba5-4b6c-87c7-473a4d89c8d0.json) | [accept](evidence/reviewer-2-2d1561f9-8a3d-452f-a37d-e3099fd935ba.json) | [accept](evidence/reviewer-3-6abfc8f5-291c-4319-9366-19bcd23808d6.json) |
| ExactNormalFormKernel | [accept](evidence/reviewer-1-09b91126-98de-4f25-8b5b-ad57f0f24357.json) | [accept](evidence/reviewer-2-eecf3103-ab10-41bb-8ece-5bec5a00edde.json) | [accept](evidence/reviewer-3-837127bf-e477-418b-9213-6dff950eccb7.json) |
| ScalarTorsionKernelWitness | [accept](evidence/reviewer-1-5ecf40be-606a-45fd-969e-e526bfc483d0.json) | [accept](evidence/reviewer-2-787d6914-a60d-4897-a986-ff00a5c0b936.json) | [accept](evidence/reviewer-3-b6de90dc-84cf-47fe-8e00-adf008e6fbe9.json) |
| CentralPolynomialEvaluation | [accept](evidence/reviewer-1-8733ab44-3b52-49bd-9c47-a10b39a6088c.json) | [accept](evidence/reviewer-2-53e030f5-ce6c-485d-9d29-84a3987413c5.json) | [accept](evidence/reviewer-3-882952ec-86c3-4b73-9a9e-b897362595c0.json) |
| PresentationAndExactModularObstruction | [accept](evidence/reviewer-1-e19abffc-2a48-43af-a63a-108a34fa68e6.json) | [accept](evidence/reviewer-2-71bbd4d2-c8c2-478d-ba4c-3cffd58e0d77.json) | [accept](evidence/reviewer-3-b3080bb4-3ef9-4e8f-9145-e3e0d882ee41.json) |
| CentralMonicDivision | [accept](evidence/reviewer-1-92e8362c-9451-410a-8352-a262e81c36aa.json) | [accept](evidence/reviewer-2-6d0a551c-595b-4cff-b8fb-db9aca2e626b.json) | [accept](evidence/reviewer-3-6951b2c2-b6c0-49d4-996a-24a20e459483.json) |
| PowersIntegralAndFieldCoefficients | [accept](evidence/reviewer-1-f4d245f1-e2af-4f52-bd75-e30d4d30a7d4.json) | [accept](evidence/reviewer-2-de9e8cf6-6fb6-4ec0-97c7-c90c3cc1d895.json) | [accept](evidence/reviewer-3-e9d54097-5797-4b77-a6d8-7018dbad9188.json) |
| FreeRootSwapOrbit | [accept](evidence/reviewer-1-942d107a-647d-4ac3-80a4-9a77d4a042c7.json) | [accept](evidence/reviewer-2-3cb6e430-c281-4001-b2e4-d97875d549d9.json) | [accept](evidence/reviewer-3-6989ec46-2731-4705-8846-46018197de03.json) |
| TrivialGroupBoundary | [accept](evidence/reviewer-1-2686622e-f8e2-4763-9f47-91d5f4557383.json) | [accept](evidence/reviewer-2-d57bfcdd-ebe5-494f-b400-4ebbd8d22a62.json) | [accept](evidence/reviewer-3-d7eacd71-1fb5-4e0b-a2ab-0c56a3d643aa.json) |
| WreathGeneratorDiagramRealization | [accept](evidence/reviewer-1-ac07f8d7-d634-433a-9391-94320796a66d.json) | [accept](evidence/reviewer-2-66091f2c-60e6-46ab-997d-d0e1ccd785a6.json) | [accept](evidence/reviewer-3-621e751e-244d-43ae-b9dd-c644f46286bf.json) |
| RightMultiplicationAntihomomorphism | [accept](evidence/reviewer-1-0522d1e4-b6d2-436e-8d6f-548b7431fa68.json) | [accept](evidence/reviewer-2-7b34e6aa-a372-43ef-aa9c-89463489d70a.json) | [accept](evidence/reviewer-3-f28088a5-c62b-4f67-9904-984970b32383.json) |

The project uses Lean `leanprover/lean4:v4.36.0-rc2` and Mathlib `65d730f7150f21fdfa32f3e73a3f549c1f96a0e9`. Source-access limits and convention checks are retained in the individual review records. Historical review responses remain preserved.
