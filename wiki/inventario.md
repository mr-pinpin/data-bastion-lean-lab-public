# Qué se publicó y qué falta

[Leer el manuscrito](https://mr-pinpin.github.io/data-bastion-report/manuscrito/) · [Consultar las fuentes](fuentes.md) · [Ver ejecuciones de integración continua](https://github.com/mr-pinpin/data-bastion-lean-lab-public/actions)

## Tercera entrega · Pruebas del manuscrito v1.1

Esta entrega incorpora los [módulos de Lean y el mapa de respaldo](../proofs/README.md), la [lista de 28 teoremas](../proofs/Claims.lean) y el [verificador](../proofs/check.sh). El manuscrito y sus nueve declaraciones conservan el texto de la primera entrega. La wiki pasa de diez a [catorce fichas](fuentes.md).

**Cómo comprobar esta revisión.** La ejecución pública se crea después de subir el commit. En [GitHub Actions](https://github.com/mr-pinpin/data-bastion-lean-lab-public/actions), elegí la ejecución cuyo identificador de commit coincida con el de la copia que estás leyendo. En una copia local podés obtenerlo con `git rev-parse HEAD`.

- El trabajo `manuscript` del [flujo de CI](../.github/workflows/formal.yml) coteja la tabla y ejecuta `sh proofs/check.sh`. Para acreditar los 28 resultados, comprobá que ese trabajo terminó con éxito y que el registro muestra los 28 nombres sin dependencias de axiomas. Si falta la ejecución o sigue en curso, la comprobación pública queda pendiente.
- El trabajo `check` corresponde a los dos ejemplos independientes del laboratorio. Su éxito por sí solo deja sin confirmar las pruebas del manuscrito.

El mapa contiene 26 filas. Incluye los 24 ejemplos y dos filas adicionales sobre pérdida total y otras obligaciones. Diecinueve filas citan uno o más teoremas. Un mismo teorema puede respaldar varias filas. La compilación también procesa declaraciones auxiliares. El control individual de axiomas cubre los 28 nombres citados.

## Entregas anteriores publicadas

| Entrega | Material disponible | Qué se puede comprobar |
|---|---|---|
| [Manuscrito v1.1](https://github.com/mr-pinpin/data-bastion-lean-lab-public/tree/464299f9420e5be31b52ec5c944ce1ae7bd69014) | [PDF](../manuscript/paper.pdf), [HTML](../manuscript/paper.html), [LaTeX](../manuscript/source/) y [nueve declaraciones con reservas](../manuscript/source/attestations/) | La [tabla de respaldo](https://mr-pinpin.github.io/data-bastion-report/manuscrito/#sec:respaldo) relaciona 24 ejemplos con 28 teoremas distintos y cuestiones pendientes. Las declaraciones identifican qué versión leyó cada autor. |
| [Laboratorio de ejemplos](https://github.com/mr-pinpin/data-bastion-lean-lab-public/tree/d41731dd9a65001bbe7652f5b276bc557e55cfac) | Lean 4.24.0, Lake, [dos ejemplos](../inventory.json), [guías](../AGENTS.md), cinco procedimientos de trabajo y diez fichas iniciales | [Ejecución aprobada de la segunda entrega](https://github.com/mr-pinpin/data-bastion-lean-lab-public/actions/runs/50448618284). El flujo comprueba los dos ejemplos, coteja el inventario, rechaza tres alteraciones y revisa patrones de las guías. |

En la segunda entrega, los dos enunciados son [Authorization.authorizedOnly](../examples/Authorization.lean) y [Receipts.atMostOnce](../experiments/Receipts.lean). El primero limita cuándo puede aceptarse una solicitud. El segundo acota los efectos nuevos en una secuencia finita para una sola acción. Esa ejecución deja fuera los 28 teoremas del manuscrito.

## Qué sigue pendiente

- **Siete filas sin teorema.** El [mapa](../proofs/README.md) identifica las preguntas abiertas. Incluso en las filas con respaldo hay que leer los supuestos. Por ejemplo, `Cut.once` trata una clave con un solo ciclo de vida. Dos claves para el mismo encargo quedan fuera de esa cota.
- **Lectura de las fuentes.** Las nueve obras citadas por la v1.1 aparecen junto con cinco referencias de método. Cada ficha espera una segunda lectura. La revisión bibliográfica sigue siendo manual.
- **Alcance de las conclusiones.** La composición de los controles, el progreso y el vínculo entre modelo e implementación requieren argumentos propios. La novedad sigue abierta.

## Fuera de esta edición

| Material | Motivo |
|---|---|
| Borradores y modelos posteriores a la v1.1 | Cambian las preguntas o los supuestos. Requieren revisión propia y consentimiento para la edición correspondiente. |
| Implementación, despliegues y mediciones | El alcance publicado son modelos defensivos abstractos. Un resultado del modelo no certifica un sistema real. |
| Historial de trabajo, conversaciones y datos personales del equipo | La reproducción se apoya en los archivos y ejecuciones públicos. Esos materiales quedan fuera del alcance de publicación. |
| Explicaciones automáticas del veredicto | La [integración opcional](../docs/kernel-and-translation.md) está desactivada. La aceptación formal corresponde al núcleo de Lean. |
