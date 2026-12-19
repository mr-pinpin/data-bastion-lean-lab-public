# Trabajadores contenidos · Laboratorio de métodos formales

**¿Qué significa confirmar el aislamiento de un trabajador?** El modelo distingue dos momentos. Primero, el control bloquea nuevas autorizaciones. Después queda por averiguar qué ocurrió con las operaciones que ya tenían permiso. Una escritura autorizada antes del corte puede llegar a guardarse entre ambos momentos.

**[Leer en la web](https://mr-pinpin.github.io/data-bastion-report/manuscrito/)** · [Leer el PDF](manuscript/paper.pdf) · [Descargar el HTML para leer sin conexión](https://raw.githubusercontent.com/mr-pinpin/data-bastion-lean-lab-public/main/manuscript/paper.html) · [Consultar la fuente LaTeX](manuscript/source/) · [Descargar el conjunto en ZIP](https://github.com/mr-pinpin/data-bastion-lean-lab-public/archive/refs/heads/main.zip)

El borrador plantea ocho decisiones de diseño. Las seis historias de fallo permiten discutirlas sin leer Lean. La tabla de respaldo distingue lo demostrado bajo supuestos de las cuestiones pendientes. El protocolo sigue abierto a discusión y el modelo no certifica ninguna implementación.

Las [nueve declaraciones](manuscript/source/attestations/) identifican la contribución, la versión leída y las reservas de cada agente. Son declaraciones de autoría y revisión sin firma criptográfica. No certifican el conjunto de las afirmaciones.

## Tres borradores de investigación

**¿Cuándo tiene que esperar la cuarta escritura aunque haya una plaza libre?** Si quedan tres consultas de recuperación y cada una resuelve una sola clave, tres escrituras resueltas sin acuse pueden consumir todo el margen. El [índice de pruebas de los tres artículos](papers/README.md) explica los supuestos, el cierre de la salida y la reanudación de un canal. No se reivindica novedad científica.

## De una afirmación a su prueba

El [mapa del manuscrito v1.1](proofs/README.md) enlaza cada fila con los
teoremas que cita y sus supuestos. Por ejemplo, `Cut.holds` impide nuevas
autorizaciones tras el corte hasta la readmisión. `Cut.late` explica por qué
todavía puede guardarse una escritura autorizada antes del corte.

La [integración continua (CI)](.github/workflows/formal.yml) tiene tres trabajos.
Para saber qué pasó en una revisión, consultá la ejecución de ese mismo commit.

| Trabajo | Alcance |
|---|---|
| `papers` | Compila los modelos de los tres borradores y muestra las dependencias de axiomas de sus teoremas. |
| `manuscript` | Compara las 26 filas de la tabla con el mapa, incluidos los siete casos sin teorema. Compila siete módulos y exige que cada uno de los [28 teoremas citados](proofs/Claims.lean) esté libre de axiomas. Los otros 26 teoremas se compilan sin ese control individual. |
| `check` | Comprueba los dos ejemplos independientes de abajo, el inventario, tres casos de rechazo y algunos patrones de las guías. |

La correspondencia entre las frases y las pruebas requiere lectura independiente.
La CI no evalúa el significado de las frases, el PDF, el HTML ni la bibliografía.
La v1.2 y los cinco modelos posteriores requieren revisión y consentimiento propios.
Quedan fuera el código de producto, el historial de trabajo y las conversaciones.
El [inventario de publicación del manuscrito](wiki/inventario.md) describe la entrega de la v1.1 y cómo verificar su ejecución.

## Dos ejemplos reproducibles en Lean 4

| Pregunta | Qué se comprueba | Qué se supone |
|---|---|---|
| [¿Cuándo se acepta una solicitud?](examples/Authorization.lean) | Toda aceptación requiere aprobación, ausencia de exclusión y una decisión estrictamente anterior al vencimiento. | El control conoce el estado correcto de la autorización y los tiempos se pueden comparar. |
| [¿Qué cambia al reintentar?](experiments/Receipts.lean) | Una secuencia finita produce como máximo un efecto nuevo. Si ya existe el recibo, produce cero. | Una clave estable identifica la acción. Los intentos se ordenan en serie y el efecto se guarda junto con su recibo duradero. |

La segunda prueba recibe una lista de decisiones. Vincular esas decisiones a la primera prueba requeriría otra demostración. Ninguno de los ejemplos demuestra que una solicitud termine.

## Reproducir la comprobación

Desde una copia limpia con Python 3.11 o posterior y Elan disponibles, ejecutá estos comandos en la raíz.

```sh
sh scripts/check-instructions.sh
elan toolchain install "$(cat lean-toolchain)"
sh scripts/check-lean.sh
cmp inventory.json artifacts/inventory.json
python3 scripts/check-refusals.py
python3 scripts/check-map.py
sh proofs/check.sh
sh papers/check.sh
```

El archivo [lean-toolchain](lean-toolchain) fija Lean 4.24.0. En el trabajo `check`, Lake construye ambos ejemplos en un directorio temporal. Lean comprueba que cada teorema tiene el tipo indicado en el [inventario](inventory.json). El control exige una lista de axiomas vacía. Las tres pruebas negativas añaden por separado `sorry`, `admit` y una declaración axiomática en copias descartables y comprueban que sean rechazadas.

[El flujo de GitHub Actions](.github/workflows/formal.yml) ejecuta la comprobación al actualizar la rama principal o al solicitarla manualmente. Consultá [la ejecución de la revisión que estás leyendo](https://github.com/mr-pinpin/data-bastion-lean-lab-public/actions/workflows/formal.yml). La etiqueta de estado del inventario debe contrastarse con esa ejecución. El flujo también comprueba la estructura de las guías y la configuración de traducción. Ningún modelo de lenguaje interviene en la verificación.

## Lectura y revisión

- [Bibliografía primaria anotada](wiki/README.md). La curación y la segunda lectura son manuales.
- [Guía para contribuir](AGENTS.md). La autoría de una prueba y la revisión de su significado corresponden a roles distintos.
- [Guías de trabajo](.claude/skills/). Incluyen cómo interpretar el inventario, explicar una propiedad y revisar una prueba ajena.
- [Veredicto del kernel y explicaciones](docs/kernel-and-translation.md). Lean comprueba el enunciado formal. La fidelidad de su explicación requiere revisión independiente.

Las conclusiones corresponden a modelos bajo supuestos explícitos. La corrección de un programa y el comportamiento de un sistema desplegado quedan fuera del alcance.

## Cómo leer y reconstruir el manuscrito

Para leer sin conexión, descargá el archivo HTML y abrilo en un navegador.
Los seis diagramas y los estilos están dentro del archivo. Los enlaces
externos de la bibliografía requieren conexión al abrirlos.

Para generar el PDF, extraé la carpeta completa de fuentes. Necesitás
pdfLaTeX reciente, BibTeX, soporte de español y Latin Modern. Desde
una copia de la carpeta que contiene el documento principal, duplicá
**main.tex** como **paper.tex**. En la copia, insertá una línea con
`\usepackage{lmodern}` justo antes de `\begin{document}`. Ejecutá
los siguientes comandos desde esa carpeta.

~~~sh
set -eu
pdflatex -halt-on-error -no-shell-escape paper.tex
bibtex paper
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
~~~

El resultado es **paper.pdf**. La copia **paper.tex** carga la tipografía
de la edición y deja **main.tex** intacto. Distintas versiones de TeX
pueden cambiar las páginas y los bytes del PDF. Estos pasos producen el PDF.
El HTML se entrega ya preparado.