# Infernus: arquitectura a nivel motor

El motor compila Luau a bytecode de una VM propia y lo entrega con un loader pequeño.
Cada pilar viene de un motor real y resuelve la debilidad concreta de ese motor.

## 1. VantVM: opMask + sbox inverso (carta fuerte)
- La VM interpreta bytecode propio; el stream de instrucciones va enmascarado: cada
  operando se XOR/suma con la fase de esa instruccion, y la fase avanza instruccion a
  instruccion a partir de la semilla del build.
- Los bytes del stream pasan por una s-box generada por build; el runtime lleva la
  tabla inversa y aplica `sboxInv[sbox[b]]` al leer.
- Regla dura: el codigo original NO sobrevive en ninguna parte. Ni strings legibles,
  ni arbol de protos con nombres, ni constantes en claro en el payload.

## 2. VantLite: pool varint zigzag + lazy decode de protos
- Pool de constantes: enteros y small ints en varint zigzag con tag numerico
  (sin alloc de string ni tonumber al decodificar).
- Lazy decode: cada prototipo guarda solo su longitud; se decodifica la primera vez
  que su closure se crea. Arranque rapido y la spec estatica nunca ve el programa entero.
- La VM de esta capa es mas liviana que la de VantVM: menos handlers, spec mas chica
  y mas dificil de seguir.

## 3. KMR2: lane evolution
- El dispatch no es estatico: las lanes (mapeo opcode -> handler y el orden de casos
  del switch) mutan mientras el script corre, con pasos gobernados por la fase.
- Una spec extraida estaticamente del binario queda vieja en cuanto el runtime avanza:
  la unica spec valida es la dinamica, y depende de la ejecucion real.

## 4. Prometheus-Rust: CFF + VM de registros compacta
- Se toma: control flow flattening con dispatcher, VM de registros compacta, velocidad.
- NO se toma: su dispatcher legible. La VM de Prometheus es la mas deobf del mercado;
  en Infernus el dispatcher vive debajo de opMask + lane evolution, nunca plano.
- Rust es opcional: fase 1 corre en Node; un port a Rust queda como mejora de
  rendimiento posterior.

## 5. Anti-tamper (base Hyperium + dos anadidos nuevos)
Policy heredada, la mejor de las que existen:
- Reportar primero: deteccion y reporte al server antes de cualquier corte.
- Corte duro SOLO ante dumper_markers (evidencia de dump real).
- Challenge del server para casos dudosos; nada de cortes por heuristica.
Anadidos nuevos de Infernus:
- Checksum del bytecode YA DESCIFRADO al usarse: el runtime verifica el hash del
  bloque cada vez que lo decodifica, no solo del blob en disco. Cualquier parche en
  memoria rompe con reporte.
- Dispatch aleatorizado por build: cada build sale con su propio orden/mapeo de
  dispatch derivado de la semilla. Dos builds del mismo script no comparten spec.

## Pipeline
```
parse Luau -> IR propio
  -> lowering (copy propagation + peepholes, heredado de Kingmor/VantLite)
  -> CFF (estilo Prometheus)
  -> compilacion a bytecode de la VM Infernus (opMask + sbox + lanes)
  -> pool varint zigzag + protos lazy
  -> empaquetado (cifrado, checksum, anti-tamper, dispatch por build)
  -> emisor final (loader + blob)
```

## Directorio
```
src/core/          IR, opcodes, fase del opMask
src/engines/vantvm/    opMask, sbox
src/engines/vantlite/  pool varint zigzag, lazy protos
src/engines/kmr2/      lane evolution
src/engines/prometheus/ CFF, VM de registros
src/tamper/        checksum al usarse, dispatch por build, dumper_markers
tests/             bateria (cada pilar con casos propios)
```

## Reglas del owner (no negociables)
- Verificacion con luau-compile; la ejecucion real solo se prueba en executor del owner.
- Cabecera del output: por definir (falcom usa "-- this file is Protect by falcom";
  Infernus definira la suya cuando el owner la elija).
- Todo lo nuevo queda del owner hasta que se diga que esta listo.
