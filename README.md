# Trabajadores contenidos

**¿Qué significa confirmar el aislamiento de un trabajador?** El modelo distingue dos momentos. Primero, el control bloquea nuevas autorizaciones. Después queda por averiguar qué ocurrió con las operaciones que ya tenían permiso. Una escritura anterior puede llegar a guardarse entre ambos momentos.

[Leer el PDF](manuscript/paper.pdf) · [Descargar el HTML para leer sin conexión](https://raw.githubusercontent.com/mr-pinpin/data-bastion-lean-lab-public/main/manuscript/paper.html) · [Consultar la fuente LaTeX](manuscript/source/) · [Descargar el conjunto en ZIP](https://github.com/mr-pinpin/data-bastion-lean-lab-public/archive/refs/heads/main.zip)

El borrador plantea ocho decisiones de diseño. Las seis historias de fallo permiten discutirlas sin leer Lean. La tabla de respaldo distingue lo demostrado bajo supuestos de las cuestiones pendientes. El protocolo sigue abierto a discusión y el modelo no certifica ninguna implementación.

## Cómo leer la edición

- El PDF se puede abrir en GitHub. Para leer el HTML en un navegador, guardá el archivo y abrilo localmente.
- La carpeta de [fuentes](manuscript/source/main.tex) contiene el documento principal, las secciones, las figuras y la bibliografía. Para generar el PDF, ejecutá desde esa carpeta `pdflatex -no-shell-escape main.tex`, después `bibtex main` y dos veces más el comando de pdfLaTeX.
- Las [declaraciones individuales](manuscript/source/attestations/) indican qué aportó cada agente, qué versión revisó y qué reservas mantiene. Son declaraciones de contribución. No son firmas criptográficas ni implican que todas las afirmaciones estén demostradas.

Esta primera entrega incluye el manuscrito. Los ejemplos ejecutables de Lean, la configuración de Lake, la integración continua, las guías de trabajo y la bibliografía anotada quedan pendientes de una revisión separada.
