# ¿Desde cuándo podemos impedir que una máquina comprometida guarde datos?

22 de diciembre de 2026

Una tarea de Kubernetes ya tenía permiso para guardar su resultado cuando pedimos aislar la máquina que la ejecutaba. En la prueba, con datos sintéticos, el servicio que administra los permisos confirmó la retirada. Aun así, la base de datos aceptó el resultado pendiente. Todavía no había registrado el aislamiento.

## Por qué importa el momento en que empezamos a contar

Si contamos desde que la base de datos registró el aislamiento, observamos **cero escrituras posteriores** de la máquina aislada. La escritura pendiente retenía un bloqueo que demoraba tanto el registro del aislamiento como una tarea de otra máquina. En la prueba de control, sin pedir ningún aislamiento, esa tarea también tuvo que esperar.

El prototipo consulta qué máquinas están aisladas cuando recibe un pedido. Estamos trabajando en una técnica conocida que consiste en volver a consultar ese registro dentro de la misma transacción que guarda el resultado. Así, la base decide si acepta la escritura y guarda el dato en una sola operación.

Con Lean, una herramienta para comprobar demostraciones matemáticas, verificamos la regla en un modelo. Una vez registrado el aislamiento, ninguna tarea de esa máquina puede guardar un resultado nuevo, aunque ya tuviera permiso. El modelo supone que el sistema identifica correctamente la máquina de cada tarea, que las transacciones siguen un único orden y que la base conserva el registro de aislamiento. La demostración se limita al modelo y se verificó por separado, fuera de las pruebas automáticas de este repositorio.

## Qué contaría como avance científico

El desafío de ingeniería es conseguir tres cosas a la vez. Queremos impedir nuevas escrituras de la máquina aislada desde que la base registra el aislamiento, reducir la espera entre el pedido y ese registro, y lograr que las demás máquinas completen tanto trabajo como en el mismo intervalo sin aislamiento. Falta comprobar las tres en un mismo ensayo del prototipo, con una prueba de control sin aislamiento.

Para entender la pregunta científica, imaginemos dos casos. En uno, nadie pidió aislar la máquina. En el otro, el aviso está en camino. Si la base de datos tiene exactamente la misma información en ambos casos cuando debe decidir, ¿cómo podría aceptar la escritura en el primero y rechazarla en el segundo?

¿Qué información necesita el sistema y cuánto debe esperar para decidir con seguridad? Demostrar un límite desconocido sobre esa espera sería un aporte científico. También lo sería demostrar una garantía más fuerte que las publicadas bajo los mismos supuestos, o conseguir la misma garantía con menos restricciones. En cada caso habría que precisar qué cambia frente a lo publicado y ofrecer pruebas que otros puedan reproducir.

También estudiamos cómo evitar que un aviso tardío dé por vigente una restricción que ya se levantó o que una orden antigua borre una restricción nueva. Para ambos problemas encontramos soluciones ya publicadas. **Todavía no identificamos un resultado que podamos presentar como original.**
