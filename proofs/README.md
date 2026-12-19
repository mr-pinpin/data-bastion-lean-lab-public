# Las pruebas que cita el manuscrito

El manuscrito cita 28 teoremas. Esta carpeta contiene los ocho archivos de
Lean 4 que los definen y los demuestran, y un control que le pide a Lean que
los compruebe. Son resultados sobre un modelo. No verifican ningún programa
ni ninguna instalación.

## Cómo comprobarlos

Desde la raíz del repositorio con Python 3.11 o posterior, Lean 4.24.0 y Lake disponibles, ejecutá ambos comandos.

```sh
python3 scripts/check-map.py
sh proofs/check.sh
```

El primer comando coteja los nombres de cada fila y busca declaraciones
axiomáticas explícitas en las fuentes. El segundo copia los archivos a un directorio nuevo y los compila con las
advertencias tratadas como errores, de modo que un `sorry` detiene la
compilación. Después le pide a Lean, para cada uno de los 28 teoremas, la
lista de axiomas de los que depende. Termina bien solo si los 28 responden
que no dependen de ningún axioma. No llama a ningún servicio ni usa
ninguna clave.

## Qué fila respalda cada teorema

Todas las filas con teoremas corresponden al trabajo
[`manuscript`](../.github/workflows/formal.yml) de integración continua.
Buscá cada nombre en el registro de ese trabajo para ver sus axiomas.
Las filas pendientes se cotejan sin asignarles una prueba.

Los nombres de las filas son los de la sección del manuscrito que dice qué
respalda cada afirmación. Una fila sin teorema figura en el manuscrito como
pendiente.

| Fila del manuscrito | Teoremas que la respaldan | Archivo |
|---|---|---|
| Debe ocurrir 1, Trabajo normal | `Cut.possible`, `Cut.delay` | `Cut.lean` |
| Debe ocurrir 2, Corte | `Cut.holds` | `Cut.lean` |
| Debe ocurrir 3, Otro nodo | Ninguno. La fila figura como pendiente | — |
| Debe ocurrir 4, Plazo | `Renewal.fixed_expiry`, `Renewal.single_cutoff`, `Renewal.pair_cutoff` | `Renewal.lean` |
| Debe ocurrir 5, Silencio | `Oracle.observers_insufficient`, `Oracle.clear_exactly_baseline` | `Oracle.lean` |
| Debe ocurrir 6, Autoridad ausente | `AuthorityIsolated.isolated` | `AuthorityIsolated.lean` |
| Debe ocurrir 7, Recuperación | `AuthorityIsolated.recovery`, `Cut.once` | `AuthorityIsolated.lean`, `Cut.lean` |
| Debe ocurrir 8, Recibo | Ninguno. La fila figura como pendiente | — |
| Debe ocurrir 9, Readmisión | Ninguno. La fila figura como pendiente | — |
| Nunca debe ocurrir 1, Concesión | `Oracle.admin_separation`, `Oracle.readmission` | `Oracle.lean` |
| Nunca debe ocurrir 2, Pedido posterior | `Cut.holds` | `Cut.lean` |
| Nunca debe ocurrir 3, Duplicado | `Cut.once` | `Cut.lean` |
| Nunca debe ocurrir 4, Memoria | `Cut.checked`, `AuthorityIsolated.withdrawn` | `AuthorityIsolated.lean`, `Cut.lean` |
| Nunca debe ocurrir 5, Falso favorable | `Oracle.ceiling` | `Oracle.lean` |
| Nunca debe ocurrir 6, Pedido alterado | `Provenance.prior_and_current` | `Provenance.lean` |
| Nunca debe ocurrir 7, Sin respuesta | `AuthorityIsolated.isolated`, `Oracle.oracle_missing_or_stale` | `AuthorityIsolated.lean`, `Oracle.lean` |
| Nunca debe ocurrir 8, Alarma | `Oracle.ceiling`, `Oracle.veto_recorded` | `Oracle.lean` |
| Nunca debe ocurrir 9, Nodo hostil | Ninguno. La fila figura como pendiente | — |
| Nunca debe ocurrir 10, Alcance | Ninguno. La fila figura como pendiente | — |
| Zona gris 1, En curso | `Cut.late`, `Cut.witness` | `Cut.lean` |
| Zona gris 2, Lectura | `Worker.cached_safe_only` | `Worker.lean` |
| Zona gris 3, Veto | `Oracle.suspect_veto`, `Oracle.examples` | `Oracle.lean` |
| Zona gris 4, Renovación | `Renewal.renewal_witness`, `Renewal.frozen_witness` | `Renewal.lean` |
| Zona gris 5, Respuesta perdida | Ninguno. La fila figura como pendiente | — |
| Pérdida total | `DomainLoss.same_report`, `DomainLoss.no_reliable_verdict` | `DomainLoss.lean` |
| Otras obligaciones | Ninguno. La fila figura como pendiente | — |

Los 28 teoremas aparecen al menos una vez en la tabla. El archivo
`Claims.lean` los enumera en el mismo orden que el control.

## Cuatro filas que conviene leer con su condición

- **`Cut.once`, a lo sumo un efecto.** La cota sale de cómo está construido
  el modelo: ningún paso devuelve una clave a su estado inicial, así que
  cada clave tiene un solo ciclo de vida. No cubre dos claves distintas
  para un mismo encargo.
- **`Cut.checked`, hubo una comprobación favorable.** El teorema dice que
  existe una comprobación favorable que justifica el paso. No dice que sea
  la del mismo intento que se está ejecutando.
- **`Oracle.clear_exactly_baseline`, el silencio no condena.** Que el
  silencio no registre ninguna exclusión es una regla de los pasos del
  modelo. Ninguno de los 28 teoremas lo demuestra.
- **`Oracle.admin_separation`, quién concede.** El teorema repite la regla
  de aprobación tal como está escrita. La aprobación es un dato de sí o no,
  y no identifica quién aprobó ni a qué exclusión responde.

## Los teoremas que el manuscrito no cita

Los siete archivos contienen 54 teoremas. El manuscrito cita 28 y el
control comprueba los axiomas de esos 28, uno por uno y por su nombre. Los
otros 26 se compilan con ellos, porque varios son pasos de sus
demostraciones, y el control no los nombra. Tres son auxiliares privados
de su archivo.

| Archivo | Teoremas que el manuscrito no cita |
|---|---|
| `Worker.lean` | `Worker.action_scoped`, `Worker.worker_no_admin`, `Worker.signals_irrelevant`, `Worker.standing` (auxiliar privado), `Worker.revoked_denied`, `Worker.sensitive_fresh`, `Worker.quarantine_blocks`, `Worker.cancel_age` (auxiliar privado), `Worker.local_revocation_bound`, `Worker.receipt_persists` (auxiliar privado), `Worker.effect_at_most_once`, `Worker.example_handoff` |
| `DomainLoss.lean` | `DomainLoss.trusted_boundary` |
| `Oracle.lean` | `Oracle.visible_cut`, `Oracle.fresh_authority`, `Oracle.authority_outage`, `Oracle.effect_safe` |
| `Provenance.lean` | `Provenance.admitted_trusted`, `Provenance.untrusted_terminal`, `Provenance.changed_or_missing_blocked`, `Provenance.withdrawn_terminal`, `Provenance.resumed_original`, `Provenance.replacement_example` |
| `AuthorityIsolated.lean` | `AuthorityIsolated.authorized`, `AuthorityIsolated.isolated_interval` |
| `Renewal.lean` | `Renewal.stale` |

## Qué supone cada archivo

Ninguno de estos supuestos está demostrado. Son las condiciones bajo las
que valen los teoremas.

| Archivo | Supone |
|---|---|
| `Worker.lean` | El tiempo se mide en milisegundos con un solo reloj de confianza. El control autentica a quien llama y verifica el permiso completo. La autoridad lleva el historial de revocaciones. Una copia recordada es exacta para su instante y no se le cambia la fecha al consultarla. Una comprobación nueva ve la decisión vigente |
| `DomainLoss.lean` | Un informe puede incluir todo el historial visible para quien lo lee. «Autorizado» significa que la política independiente lo permite de verdad, diga lo que diga el informe. En los dos últimos resultados no sobrevive ningún testigo de confianza |
| `Oracle.lean` | El control autentica a quienes declaran, vincula cada declaración a su alcance y da un lugar a cada parte distinta. Su reloj y su registro de exclusiones son de confianza. No se supone que las declaraciones sean correctas ni que las fallas sean independientes |
| `Provenance.lean` | Un punto de entrada fijo clasifica el pedido original y entrega un trabajo canónico. El control emite la referencia. Un trabajador no puede escribir ni la clasificación ni la admisión. Quien reparte el trabajo puede presentar trabajo cambiado, incluso con otro trabajador. La comprobación y el efecto son una sola decisión en serie |
| `AuthorityIsolated.lean` | Cada intento consulta al control en su propia decisión. La respuesta de la autoridad está viva y autenticada, o falta. Las declaraciones no cambian el reloj, la exclusión, la admisión original, el recibo ni el retiro. El almacén respeta al control. Un recibo no crea un segundo efecto |
| `Renewal.lean` | Una pérdida fuera del control no se anuncia. El paso del tiempo no implica veto, exclusión ni revocación. La renovación del permiso es un dato aparte de la llegada de una declaración favorable |
| `Cut.lean` | Un nodo fijo y una clave admitida. Los límites entre eventos son abstractos y no modelan tiempos. Los datos de entrada son instantáneas de confianza para esa clave y ese nodo. El emisor y el almacén son fieles. Un evento de readmisión significa que hubo una aprobación independiente |

## Qué no muestran

- Que el trabajo termine. Hay un teorema de posibilidad, y ninguno de progreso.
- Que las piezas compuestas formen un sistema correcto. Cada archivo cumple
  su enunciado, y la composición no está demostrada.
- Nada sobre varias copias del control, sobre las personas que aprueban una
  readmisión ni sobre la detección de una pérdida.
- Nada sobre un programa. La correspondencia entre este modelo y cualquier
  código sigue pendiente.

## Qué quedó fuera, y por qué

| Qué | Por qué |
|---|---|
| Cinco modelos escritos después de la edición publicada del manuscrito: intentos atados a su autorización, cancelación, progreso con y sin cancelación, y lo que observa el flujo | Nadie más que sus autores los revisó y el manuscrito publicado no los cita |
| Otros modelos del proyecto que el manuscrito publicado no cita | No respaldan ninguna fila de la tabla |
| Código del producto, historial y referencias internas | No forman parte de un modelo y no se publican |

Los archivos de esta carpeta difieren de los originales de trabajo en
comentarios y en dos cadenas de ejemplo, los nombres de dos trabajos. Esas
cadenas aparecen en el enunciado de un teorema de ejemplo y en definiciones
que usan otros dos. El significado de los enunciados es el mismo, porque
las demostraciones solo comparan si dos cadenas son iguales. Los nombres de las operaciones del modelo son
etiquetas abstractas.
