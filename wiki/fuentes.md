# Bibliografía primaria anotada

[Volver a las preguntas y al procedimiento de revisión](README.md)

Las fechas indican la última consulta directa. El estado corresponde al segundo lector. Las recomendaciones de uso son propuestas del laboratorio. La originalidad de una combinación de ideas sigue abierta.

## Revocación

[Formal Analysis of Dynamic, Distributed File-System Access Controls](https://dl.ifip.org/db/conf/forte/forte2006/ChaudhuriA06.pdf) — Avik Chaudhuri y Martín Abadi, FORTE 2006, página 8 del PDF.

Lectura 2026-12-19 · pendiente

**Uso.** Los autores distinguen comunicar una revocación al almacenamiento y dejar que un permiso emitido expire. Identificar cuál de esas condiciones representa cada dato de entrada de la decisión.

**Límite.** Comparar dos instantes no demuestra que la noticia de una exclusión haya llegado.

## Recibos

[Implementing Linearizability at Large Scale and Low Latency](https://web.stanford.edu/~ouster/cgi-bin/papers/rifl.pdf) — Collin Lee, Seo Jin Park, Ankita Kejriwal, Satoshi Matsushita y John Ousterhout, SOSP 2015, página 3 del PDF.

Lectura 2026-12-19 · pendiente

**Uso.** RIFL requiere conservar el registro de finalización junto con los cambios de la operación. Preguntar cómo vuelve a encontrarse el registro en un reintento.

**Límite.** Un indicador lógico de recibo presupone la asociación correcta con la acción. Deja fuera las interrupciones del almacenamiento.

## Progreso

[Defining Liveness](https://www.cs.cornell.edu/fbs/publications/DefLiveness.pdf) — Bowen Alpern y Fred B. Schneider, Information Processing Letters 21, 1985, páginas 181–185.

Lectura 2026-12-19 · pendiente

**Uso.** Distinguir lo que una ejecución finita puede refutar de una promesa de terminación eventual. Dos efectos refutan la unicidad.

**Límite.** La unicidad por sí sola admite que ningún intento termine.

## Refinamiento

[The Existence of Refinement Mappings](https://lamport.azurewebsites.net/pubs/abadi-existence.pdf) — Martín Abadi y Leslie Lamport, informe de 1988, resumen y sección inicial.

Lectura 2026-12-19 · pendiente

**Uso.** Relacionar estados y comportamientos concretos con los que permite la especificación abstracta. Enumerar qué puede observar quien recibe una respuesta.

**Límite.** Una demostración en la especificación deja por construir esa relación para cualquier implementación.

## Inducción

[Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/Inductive-Types/) — Jeremy Avigad, Leonardo de Moura, Soonho Kong y Sebastian Ullrich, capítulo 7, tipos inductivos.

Lectura 2026-12-19 · pendiente

**Uso.** Revisar el caso de lista vacía y qué hipótesis sobre el resto de la lista se necesita al procesar el primer intento.

**Límite.** Una lista finita describe un orden. La concurrencia requiere explicar cómo se obtiene ese orden.

## Axiomas

[The Lean Language Reference, Axioms](https://lean-lang.org/doc/reference/4.24.0/Axioms/) — Equipo de Lean, versión 4.24.0, apartado sobre dependencias de axiomas.

Lectura 2026-12-19 · pendiente

**Uso.** Consultar `#print axioms` para conocer las dependencias directas e indirectas de cada declaración y contrastarlas con la política del laboratorio.

**Límite.** Una lista vacía sigue siendo compatible con una hipótesis demasiado fuerte escrita en el propio enunciado.

## Lake

[The Lean Language Reference, Lake](https://lean-lang.org/doc/reference/4.24.0/Build-Tools-and-Distribution/Lake/) — Equipo de Lean, versión 4.24.0, espacios de trabajo y construcción de objetivos.

Lectura 2026-12-19 · pendiente

**Uso.** Registrar la versión fijada y comprobar qué objetivos construye Lake. Revisar que los dos ejemplos estén incluidos en el recorrido del verificador.

**Límite.** El éxito de un objetivo no informa por sí solo qué declaraciones faltan en el inventario.

## Manuscritos

[OpenAI Math](https://github.com/openai/math) — OpenAI, guía de navegación y versiones del repositorio.

Lectura 2026-12-19 · pendiente

**Uso.** Vincular el manuscrito, las pruebas que lo respaldan y las instrucciones para regenerar artefactos. Mantener la misma revisión en todos ellos.

**Límite.** La organización de una colección no certifica el contenido ni la prioridad de una idea.

## Enunciado

[Formalizing Fermat's Last Theorem](https://www.anthropic.com/research/formalizing-fermats-last-theorem) — Anthropic, 2026, descripción del flujo de formalización.

Lectura 2026-12-19 · pendiente

**Uso.** Separar la lectura del enunciado de la construcción de su prueba. Pedir al revisor que identifique las hipótesis que cambian la conclusión antes de leer la explicación.

**Límite.** Es una descripción de método. La equivalencia de la intención y la fórmula requiere su propio juicio.

## Revisión

[Learning more about Claude's mathematical capabilities](https://www.anthropic.com/research/riemann-zeta) — Anthropic, 2026, revisión del argumento y validación formal.

Lectura 2026-12-19 · pendiente

**Uso.** Separar la búsqueda de antecedentes, la búsqueda de contraejemplos y la comprobación formal. Registrar quién revisó el alcance con independencia del autor.

**Límite.** La experiencia descrita no acredita una revisión externa del laboratorio. La lectura independiente sigue pendiente mientras no conste su dictamen.
