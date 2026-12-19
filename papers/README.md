# Cierre y reanudación · Pruebas de tres borradores de investigación

Estos modelos estudian qué puede saber un supervisor al cortar el acceso de un trabajador. Los resultados dependen de las hipótesis de cada modelo. No se reivindica novedad científica ni se certifica una implementación.

Con Python 3.11 o posterior y [Lean 4.24.0](../lean-toolchain) con Lake, ejecutá desde la raíz del laboratorio

```sh
sh papers/check.sh
```

## A · ¿Cuándo puede entrar otra escritura?

Con una plaza y tres consultas disponibles después de cubrir el trabajo anterior, la cuarta escritura debe esperar si las tres anteriores terminaron sin acuse. Cada consulta informa el resultado de una sola clave. Los resultados son independientes y los acuses son individuales, anónimos y sin duplicados. Una llamada que devuelve todo el lote cambia el presupuesto.

Buscá `exactRule` en [LocalAdmission](LocalAdmission.lean) y `traceCriterion` en [AdmissionHistory](AdmissionHistory.lean). El segundo compara las ejecuciones admitidas usando el historial visible completo con las que admite la regla de dos contadores. [Cut](../proofs/Cut.lean) distingue el corte de la cancelación de una operación previa.

[ClosureView](ClosureView.lean) · [RecoveryQueries](RecoveryQueries.lean) · [RecoveryMargin](RecoveryMargin.lean) · [SlotRelease](SlotRelease.lean) · [LocalAdmission](LocalAdmission.lean) · [AdmissionHistory](AdmissionHistory.lean) · [OrderedRecords](OrderedRecords.lean) · [Exposure](Exposure.lean) · [Allowance](Allowance.lean) · [Carry](Carry.lean) · [ExposureClosure](ExposureClosure.lean) · [ExposureBridge](ExposureBridge.lean) · [SharedCap](SharedCap.lean) · [Survivors](Survivors.lean)

## B · ¿Puede cruzar otra respuesta?

En [OutletEnds](OutletEnds.lean), `exactEnds` compara lo emitido con lo que cruzó una frontera abierta tras cerrar los datos. Se cuentan solo respuestas de esa generación desde el inicio, sin pérdidas ni duplicaciones. [EndConditions](EndConditions.lean) muestra cómo cambia el resultado con pérdidas, copias o lecturas separadas.

[QueuedReply](QueuedReply.lean) · [QueueObservation](QueueObservation.lean) · [HiddenStage](HiddenStage.lean) · [OutletOrder](OutletOrder.lean) · [Outlets](Outlets.lean) · [OutletView](OutletView.lean) · [OutletLoss](OutletLoss.lean) · [OutletBudget](OutletBudget.lean) · [OutletsBudget](OutletsBudget.lean) · [OutletEnds](OutletEnds.lean) · [EndConditions](EndConditions.lean)

## C · ¿Qué permite reanudar el trabajo?

En [TwinCut](TwinCut.lean), `resumeExact` y `resumeBlocked` comparan dos decisiones al levantar la cuarentena en un canal abierto. La cuarentena llega al control sin demora. Para una escritura ya autorizada que espera en otra réplica, consultá [TwinApply](TwinApply.lean).

[ChannelExamples](ChannelExamples.lean) reúne los ejemplos de revisión. Buscá `Duration.oldDenial` para una denegación vencida, `Duration.untilOpen` para el bloqueo sin reapertura y `CostExamples.reversal` para el costo de renovar la decisión.

[Twin](Twin.lean) · [TwinCost](TwinCost.lean) · [TwinCut](TwinCut.lean) · [CounterGuard](CounterGuard.lean) · [VersionedApply](VersionedApply.lean) · [DelayedApply](DelayedApply.lean) · [TwinApply](TwinApply.lean) · [ChannelExamples](ChannelExamples.lean)

## Cómo leer el resultado

El [control](check.sh) compila en una carpeta temporal los [33 módulos de estos borradores](modules.txt) y seis del manuscrito, incluido `Cut`. Trata las advertencias como errores. Lean enumera los teoremas con ubicación en la fuente y rechaza axiomas locales o dependencias de axiomas. El registro muestra la salida de `#print axioms` para los 409 teoremas exportados y de `collectAxioms` para los 41 auxiliares privados. El recuento incluye dependencias y ejemplos.

El trabajo `papers` de [integración continua](../.github/workflows/formal.yml) ejecuta la misma orden. Para comprobar una revisión, buscá la ejecución del mismo commit y verificá que ese trabajo haya terminado correctamente. Los trabajos de los dos ejemplos y del manuscrito v1.1 tienen sus propios controles. La correspondencia de cada frase con su enunciado formal requiere una lectura independiente.
