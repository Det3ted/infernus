# Infernus

Obfuscador de Luau a nivel motor. No ofusca texto: compila el script a una VM propia.
Une lo mejor de cada motor existente en uno solo, corrigiendo la debilidad de cada uno:

| Pilar | De donde viene | Que aporta |
|---|---|---|
| opMask + sbox inverso | VantVM | El bytecode no sobrevive descifrado en ninguna parte |
| Pool varint zigzag + lazy decode | VantLite | Arranque rapido, se decodifica solo lo que corre |
| Lane evolution | KMR2 | El dispatch muta en runtime, la spec estatica no sirve |
| CFF + VM de registros compacta | Prometheus-Rust | Velocidad y control flow aplastado, SIN su dispatcher legible |
| Anti-tamper + checksum al usarse + dispatch por build | Hyperium / nuevo | Reporte primero, corte solo ante dumper_markers, verificacion en runtime |

Estado: fase 0 (scaffold + arquitectura). Roadmap en `docs/ROADMAP.md`, diseno completo en `docs/ARQUITECTURA.md`.

Repo privado, uso del owner hasta que se diga lo contrario.
