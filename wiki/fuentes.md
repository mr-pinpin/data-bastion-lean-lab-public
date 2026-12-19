# Fuentes primarias anotadas

[Guía por preguntas](README.md) · [Inventario de publicación](inventario.md) · [Bibliografía de la v1.1](../manuscript/source/refs.bib)

Cada ficha indica qué parte se consultó el 19 de diciembre de 2026. El estado se refiere a la revisión independiente de esta lectura. Para saber qué comprobó Lean hay que mirar la ejecución correspondiente a la revisión del código.

## Revocación

Avik Chaudhuri y Martín Abadi. [Formal Analysis of Dynamic, Distributed File-System Access Controls](https://dl.ifip.org/db/conf/forte/forte2006/ChaudhuriA06.pdf). FORTE 2006, pp. 99–114. Lectura del resumen y la sección 4, en especial la página 8 del PDF.

**Resultado.** Los autores comparan una comprobación centralizada con otra distribuida. En el diseño con caducidad, una revocación puede hacerse efectiva recién cuando vence el permiso emitido.

**Supuestos.** El emisor fija un vencimiento, el almacenamiento lo comprueba y la política especifica desde cuándo rige el cambio.

**Límite.** La caducidad por sí sola deja abierta la persistencia de una escritura ya autorizada.

**Aplicación.** [Qué significa retirar un permiso](https://mr-pinpin.github.io/data-bastion-report/manuscrito/#qué-significa-retirar-un-permiso). En [Authorization.authorizedOnly](../examples/Authorization.lean), la igualdad entre la hora de decisión y el vencimiento ya impide aceptar.

**Estado.** Segunda lectura pendiente.

## Consistencia

Ruoming Pang, Ramon Caceres, Mike Burrows, Zhifeng Chen, Pratik Dave, Nathan Germer, Alexander Golynski, Kevin Graney, Nina Kang, Lea Kissner, Jeffrey L. Korn, Abhishek Parmar, Christina D. Richards y Mengzhi Wang. [Zanzibar: Google’s Consistent, Global Authorization System](https://www.usenix.org/system/files/atc19-pang.pdf). USENIX ATC 2019, pp. 33–46. Lectura de la sección 2.2.

**Resultado.** El cliente asocia al contenido una marca temporal emitida por el servicio. La comprobación posterior debe consultar permisos en una versión al menos tan reciente como esa marca.

**Supuestos.** El cliente guarda la marca junto al cambio de contenido y la devuelve al consultar. El servicio puede ordenar las versiones.

**Límite.** Un permiso aún vigente puede reflejar una política antigua. Su fecha de vencimiento no identifica los cambios observados.

**Aplicación.** [Qué lecturas toleran memoria](https://mr-pinpin.github.io/data-bastion-report/manuscrito/#qué-lecturas-toleran-memoria). Para cada lectura habría que indicar qué cambio de permisos exige haber visto.

**Estado.** Segunda lectura pendiente.

## Sospechas

Tushar Deepak Chandra y Sam Toueg. [Unreliable Failure Detectors for Reliable Distributed Systems](https://www.cs.cornell.edu/info/people/sam/FDpapers.html). Journal of the ACM 43(2), 1996, pp. 225–267. Lectura limitada al resumen de los autores, entrada CT96.

**Resultado.** Ciertas clases de detectores permiten resolver consenso incluso si cometen errores. Importan tanto las fallas que llegan a detectar como las sospechas equivocadas.

**Supuestos.** El estudio considera procesos que se detienen en un sistema asíncrono y distingue clases de detectores con propiedades explícitas.

**Límite.** Una sospecha aislada no acredita una falla. El resumen tampoco establece cómo tratar a un observador que miente deliberadamente.

**Aplicación.** [Un observador deja de responder](https://mr-pinpin.github.io/data-bastion-report/manuscrito/#un-observador-deja-de-responder). Distinguir el silencio de la decisión de excluir.

**Estado.** Lectura del artículo completo y segunda lectura pendientes.

## Votación

David K. Gifford. [Weighted Voting for Replicated Data](https://lass.cs.umass.edu/~shenoy/courses/spring04/677/readings/gifford.pdf). Séptimo ACM Symposium on Operating Systems Principles, 1979, pp. 150–162. Lectura del resumen y del planteo inicial.

**Resultado.** Si los umbrales de votos exigidos para leer y escribir suman más que el peso total, todo grupo de lectura comparte al menos una réplica con cada grupo de escritura.

**Supuestos.** Los dos grupos se cuentan sobre las mismas réplicas, con pesos fijos y sin contar dos veces la misma réplica.

**Límite.** Compartir un miembro no demuestra que su respuesta se produjo después de la alarma.

**Aplicación.** [Quién sabe que hay un veto](https://mr-pinpin.github.io/data-bastion-report/manuscrito/#quién-sabe-que-hay-un-veto). Revisar el caso de dos respuestas válidas emitidas antes de la sospecha.

**Estado.** Segunda lectura pendiente.

## Recibos

Collin Lee, Seo Jin Park, Ankita Kejriwal, Satoshi Matsushita y John Ousterhout. [Implementing Linearizability at Large Scale and Low Latency](https://web.stanford.edu/~ouster/cgi-bin/papers/rifl.pdf). ACM SOSP 2015, pp. 71–86. Lectura de la descripción de RIFL, página 3 del PDF.

**Resultado.** RIFL permite reconocer una solicitud repetida mediante su identificador y el registro duradero del resultado. El reintento puede recuperar ese resultado.

**Supuestos.** El registro y el efecto se hacen visibles juntos. El reintento llega al registro correcto y este sigue disponible mientras pueda ser necesario.

**Límite.** Modelar el recibo como un dato lógico deja sin demostrar la recuperación ante interrupciones o el traslado del registro.

**Aplicación.** [Receipts.atMostOnce](../experiments/Receipts.lean) limita los efectos nuevos para una acción. [La respuesta perdida](https://mr-pinpin.github.io/data-bastion-report/manuscrito/#se-pierde-la-respuesta-y-luego-se-rechaza-el-reintento) muestra por qué un rechazo posterior deja dudas sobre el pasado.

**Estado.** Segunda lectura pendiente.

## Progreso

Bowen Alpern y Fred B. Schneider. [Defining Liveness](https://www.cs.cornell.edu/fbs/publications/DefLiveness.pdf). Information Processing Letters 21(4), 1985, pp. 181–185. Lectura de las definiciones de seguridad y progreso y del resultado de descomposición.

**Resultado.** Una infracción de seguridad tiene un prefijo finito que ninguna continuación repara. Una propiedad de progreso admite desde cada prefijo finito alguna continuación que la satisface.

**Supuestos.** Las propiedades se interpretan sobre secuencias infinitas de estados. Hay que precisar qué ejecuciones permite el modelo.

**Límite.** Un límite de un efecto permite cero. Una espera finita, por larga que sea, no refuta una promesa de terminación sin plazo.

**Aplicación.** [Cómo pasar del ejemplo a una prueba](https://mr-pinpin.github.io/data-bastion-report/manuscrito/#cómo-pasar-del-ejemplo-a-una-prueba). Separar el límite de efectos de las condiciones para otro intento.

**Estado.** Segunda lectura pendiente.

## Refinamiento

Martín Abadi y Leslie Lamport. [The Existence of Refinement Mappings](https://lamport.azurewebsites.net/pubs/abadi-existence.pdf). Digital Equipment Corporation, Systems Research Center, informe 29, 14 de agosto de 1988. Lectura del resumen y la introducción.

**Resultado.** Una función de refinamiento traduce estados y pasos concretos a estados y pasos abstractos de modo que los comportamientos resultantes estén permitidos por la especificación.

**Supuestos.** Hay que fijar las observaciones visibles y las conductas permitidas en ambos niveles. El resultado de existencia requiere condiciones adicionales y admite variables auxiliares.

**Límite.** La existencia bajo esas condiciones deja pendiente construir la correspondencia para un programa concreto.

**Aplicación.** [Qué habría que demostrar](https://mr-pinpin.github.io/data-bastion-report/manuscrito/#qué-habría-que-demostrar). Comprobar que ocultar un paso interno conserva lo que se observa al consultar el recibo tras el acuse.

**Estado.** Segunda lectura pendiente.

## Inducción

Jeremy Avigad, Leonardo de Moura, Soonho Kong y Sebastian Ullrich. [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/Inductive-Types/). Edición web, capítulo 7, sección 7.7, «Inductive Families».

**Resultado.** Una familia inductiva permite indexar la evidencia por el estado al que se llegó. Un constructor representa el inicio y otros representan los pasos posibles.

**Supuestos.** Los constructores deben abarcar todas las rutas de interés. Para demostrar una propiedad por inducción se necesita el caso inicial y su conservación en cada paso.

**Límite.** Una transición omitida queda fuera de la prueba.

**Aplicación.** [Cómo pasar del ejemplo a una prueba](https://mr-pinpin.github.io/data-bastion-report/manuscrito/#cómo-pasar-del-ejemplo-a-una-prueba). Revisar qué estados se consideran alcanzables antes de interpretar una propiedad sobre ellos.

**Estado.** Segunda lectura pendiente.

## Veil

Verse Lab. [Veil, tutorial FloodSet](https://github.com/verse-lab/veil/blob/main/Examples/Tutorial/FloodSet.lean) y [FloodSetLiveness](https://github.com/verse-lab/veil/blob/main/Examples/Demo/FloodSet/FloodSetLiveness.lean). Ejemplos en Lean 4, rama principal consultada el 19 de diciembre de 2026. Lectura del escenario inicial del tutorial y de la declaración del modelo temporal.

**Resultado.** El tutorial presenta el acuerdo por rondas y la comprobación de invariantes. El segundo módulo formula propiedades temporales por separado.

**Supuestos.** Las rondas son síncronas y hay un límite de procesos que pueden detenerse definitivamente.

**Límite.** El comportamiento de un proceso que se detiene difiere del de un observador que sigue enviando respuestas incorrectas.

**Aplicación.** [El oráculo se equivoca](https://mr-pinpin.github.io/data-bastion-report/manuscrito/#el-oráculo-se-equivoca-a-favor-del-trabajador). Al reutilizar el método de prueba, explicitar qué fallas admite el nuevo modelo.

**Estado.** Segunda lectura pendiente. Consulta de código sin ejecución.

## Axiomas

Equipo de Lean. [The Lean Language Reference, Axioms](https://lean-lang.org/doc/reference/4.24.0/Axioms/). Versión 4.24.0, apartado sobre `#print axioms`.

**Resultado.** El comando informa los axiomas de los que una declaración depende, incluso a través de otras definiciones.

**Supuestos.** Hay que cargar la declaración correcta y cotejar su tipo y nombre con el inventario de la misma versión.

**Límite.** Una lista de axiomas vacía es compatible con una hipótesis imposible de satisfacer.

**Aplicación.** En [Authorization.authorizedOnly](../examples/Authorization.lean), contrastar la implicación con una regla que rechazara siempre. También cumpliría la condición necesaria.

**Estado.** Segunda lectura pendiente.

## Lake

Equipo de Lean. [The Lean Language Reference, Lake](https://lean-lang.org/doc/reference/4.24.0/Build-Tools-and-Distribution/Lake/). Versión 4.24.0. Lectura de la organización del espacio de trabajo y la definición de objetivos de biblioteca.

**Resultado.** Lake organiza la construcción por objetivos y dependencias. La selección de objetivos determina qué módulos se solicitan.

**Supuestos.** Se necesita identificar el compilador, la configuración del paquete y el comando empleado.

**Límite.** Una compilación correcta puede omitir un módulo que nunca se pidió.

**Aplicación.** Para [Receipts.atMostOnce](../experiments/Receipts.lean), seguir el módulo desde [la configuración](../lakefile.toml) hasta el [inventario de los ejemplos](../inventory.json).

**Estado.** Segunda lectura pendiente.

## Manuscritos

OpenAI. [Math](https://github.com/openai/math). Catálogo de manuscritos y artefactos de prueba. README de la edición consultada el 19 de diciembre de 2026, apartados de navegación y versiones.

**Resultado.** El catálogo relaciona manuscritos con formalizaciones disponibles y configuraciones de verificación, y explica cómo conservar ediciones anteriores.

**Supuestos.** Para repetir una comprobación hay que identificar la edición, los artefactos correspondientes y la configuración utilizada.

**Límite.** El registro de una obra en el catálogo no certifica todas sus afirmaciones ni su originalidad.

**Aplicación.** [Qué respalda cada afirmación](https://mr-pinpin.github.io/data-bastion-report/manuscrito/#sec:respaldo). Enlazar cada fila con un enunciado concreto y la ejecución que lo comprobó.

**Estado.** Segunda lectura pendiente.

## Enunciado

Anthropic. [Formalizing Fermat’s Last Theorem](https://www.anthropic.com/research/formalizing-fermats-last-theorem). 4 de septiembre de 2026. Lectura de la introducción y la descripción de la formalización en Lean.

**Resultado.** El equipo describe cómo expresó en Lean una demostración matemática y sometió el resultado formal a comprobación por computadora.

**Supuestos.** La interpretación del resultado depende de que definiciones y enunciado formal representen la pregunta matemática original.

**Límite.** La comprobación de un término de prueba deja abierta la adecuación de la traducción de la pregunta.

**Aplicación.** [Receipts.atMostOnce](../experiments/Receipts.lean). Antes de leer la demostración, pedir al revisor que explique por qué el enunciado admite una lista vacía sin efectos.

**Estado.** Segunda lectura pendiente. Se consultó el relato del equipo, sin reproducir la demostración.

## Revisión

Anthropic. [Learning more about Claude’s mathematical capabilities](https://www.anthropic.com/research/riemann-zeta). 10 de agosto de 2026. Lectura de la introducción y la sección 3 sobre el método de trabajo.

**Resultado.** El equipo documenta la búsqueda de antecedentes, el examen de contraejemplos y la comprobación del argumento como tareas diferenciadas.

**Supuestos.** Cada lector necesita la afirmación precisa y el material que se usó para respaldarla.

**Límite.** La búsqueda de antecedentes puede ser incompleta. La revisión descrita por otro equipo no constituye un dictamen sobre este laboratorio.

**Aplicación.** [Revisión crítica](https://mr-pinpin.github.io/data-bastion-report/manuscrito/#revisión-crítica). Para cada afirmación anotar qué hecho la refutaría y qué supuesto excluye ese caso.

**Estado.** Segunda lectura pendiente. Se evaluó la metodología descrita, sin verificar el resultado matemático.
