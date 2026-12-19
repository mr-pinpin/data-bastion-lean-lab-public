# Wiki del laboratorio formal

**¿Qué autoriza una acción y qué evita repetir su efecto?** Esta guía orienta la lectura de dos enunciados abstractos. Las fuentes explican las decisiones del modelo. Para saber qué se comprobó, consultar el inventario de pruebas y la salida del verificador de la misma revisión.

[Qué se publicó y qué falta](inventario.md) · [Catorce fichas anotadas](fuentes.md) · [Manuscrito en la web](https://mr-pinpin.github.io/data-bastion-report/manuscrito/)

## Empezar por un caso

### Si el permiso vence justo ahora

`Authorization.authorizedOnly` exige que al aceptar haya aprobación, que no haya exclusión y que el instante de decisión sea estrictamente anterior al vencimiento. Revisar el borde de igualdad incluso cuando quien pide la acción dice que todo está bien. Preguntar de dónde salen el tiempo y la exclusión. El enunciado los recibe como datos.

Leer [revocación y caducidad](fuentes.md#revocación) y [dependencias de una prueba](fuentes.md#axiomas). Como control de la especificación, imaginar una regla que rechace siempre. También satisfaría esta implicación. Si se busca disponibilidad hace falta otra propiedad.

### Si el control recibe información antigua

Una respuesta todavía vigente puede haberse emitido antes de una exclusión. Conviene preguntar primero qué versión de la política se observó, después qué se sabe de cada participante y por último si los grupos de respuesta se cruzan.

Leer [consistencia](fuentes.md#consistencia), [detectores de fallas](fuentes.md#sospechas) y [votación](fuentes.md#votación).

### Si se pierde la respuesta

`Receipts.atMostOnce` limita los efectos en una lista finita de intentos para la misma acción. Con recibo previo el límite es cero. Sin él, el límite es uno. Una ejecución sin efectos cumple ambos límites. Revisar qué pasaría si un reintento cambiara de clave o si guardar el efecto y el recibo fueran dos pasos interrumpibles.

Leer [registro duradero](fuentes.md#recibos), [seguridad y progreso](fuentes.md#progreso) y [refinamiento](fuentes.md#refinamiento). Una garantía en el modelo deja abierta la correspondencia con un almacén concreto.

## Para quien escribe y revisa

- [Inducción](fuentes.md#inducción) y [compilación con Lake](fuentes.md#lake) para contrastar la definición y su prueba desde un checkout limpio.
- [Veil](fuentes.md#veil) para separar una propiedad que se conserva en cada paso de una promesa sobre el futuro.
- [Manuscritos y artefactos](fuentes.md#manuscritos) para separar los textos fuente de los resultados regenerables.
- [Control del enunciado](fuentes.md#enunciado) y [revisión independiente](fuentes.md#revisión) para localizar diferencias entre una explicación y la fórmula aceptada por el kernel de Lean, el componente que comprueba las pruebas.

## Curación recurrente

La revisión se propone cada semana y antes de modificar un supuesto. El proceso es manual. Las catorce fichas de [fuentes](fuentes.md) siguen pendientes de segunda lectura. Las actualizaciones se registran en esta wiki. La [bibliografía del manuscrito](../manuscript/source/refs.bib) solo cambia con una nueva edición.

1. Leer la fuente primaria e identificar la sección que respalda la ficha. Registrar cita completa, enlace primario, alcance de lectura y fecha.
2. Distinguir el resultado original de la aplicación que se propone en este laboratorio. Explicitar supuestos, límites y vínculo con un teorema o una sección.
3. Pedir a un segundo lector que coteje el alcance y los límites. Conservar las objeciones junto a la ficha hasta resolverlas. Marcar la lectura pendiente al cambiar de edición y registrar el nuevo dictamen antes de darla por revisada.
4. Revisar las afirmaciones afectadas si una fuente cambia o se retira. Registrar los cambios en el historial de esta carpeta. Actualizar el inventario de publicación solo con evidencia pública de cada entrega y de la ejecución correspondiente.

La integración continua no verifica el contenido de las fuentes ni automatiza su curación. La novedad de una propuesta requiere una revisión bibliográfica propia.
