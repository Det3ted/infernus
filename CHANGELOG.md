# Changelog — Infernus

## 0.2.0 — Hardening del engine unico (estilo Luraph)

Esta version no cambia la arquitectura (sigue siendo UN SOLO engine,
`infernus`, construido sobre VantLite: wire VLR5.1, pool zigzag + lazy
decode, lanes KMR2, opMask, CFF estilo Prometheus, anti-dump). Lo que
cambia es cuanto esfuerzo le cuesta a un analista estatico o a alguien
leyendo el Lua generado a mano reconstruir el engine, sin tocar la
API (`build(source, opts)`) ni el formato de salida.

### Añadido

- **Cifrado por piezas del runtime, de clave estatica a keystream real.**
  Las piezas en las que se parte el chunk del VM (tabla `vlRT`, campo
  posicional `[1]=indice de contenido`) ya no usan una clave de 1 byte
  fija por pieza (`(byte - kk) % 256`, forzable por fuerza bruta en 256
  intentos y vulnerable a analisis de frecuencia de caracteres Lua). Ahora
  cada pieza lleva su propio LCG de 32 bits (`z, mul, add`, campos
  `[2]`, `[3]`, `[4]`) — el mismo esquema que ya protegia los bloques de
  proto en `vlLoadBlock` — asi que el keystream evoluciona byte a byte y
  nunca se repite dentro de una pieza.
  _Archivos:_ `src/vantlite/engine.js` (encode lado JS), loader embebido
  en el wrapper (decode lado Lua).

- **Numeros magicos ofuscados algebraicamente.** La clave `STRK`, el hash
  de integridad de la imagen (`vlHash~=...`) y el tamano original antes de
  LZSS (`vlInflate(vlImage, N, ...)`) ya no aparecen como literales planos
  en el Lua generado: cada uno se escribe ahora como una expresion
  aritmetica equivalente (`cipher.numExpr`, que ya existia en `cipher.js`
  pero no se usaba en ningun lado del pipeline). Mismo valor en tiempo de
  ejecucion, pero ya no hay un numero suelto que grite "esta es la clave"
  al grep-ear el output.
  _Archivo:_ `src/vantlite/engine.js`.

- **Estados senuelo (decoy) en el dispatch CFF.** El dispatch de la VM
  (maquina de estados con ids por build, 3 rondas, transformacion afin
  invertible `T(x)=(a*x+b) % 16384`) ahora mezcla, ademas de los ~61
  opcodes reales, un puñado de ramas `elseif st==ID then ... end st=0`
  con ids tomados de huecos libres del espacio 1..127 que ningun opcode
  real ocupa. Como el wire siempre decodifica a un opcode real, estas
  ramas son codigo muerto por construccion — nunca se ejecutan — pero
  usan el mismo formato y estilo que las reales, asi que alguien leyendo
  el dispatch a mano ve mas ramas de las que hay opcodes, sin forma de
  distinguir cuales son reales sin instrumentar la ejecucion.
  Se probo formalmente que esto no puede tapar ni romper una rama real:
  `T` es una biyeccion mod 16384 (`a` siempre impar, coprimo con 2^14), y
  todos los ids base (reales + senuelo) son valores distintos entre si en
  el dominio 1..127 compartido sin solape — dos ids base distintos jamas
  producen la misma transformada tras el mismo numero de rondas.
  _Archivo:_ `src/vantlite/runtime.js` (`emitDispatch`).

- **Suite de pruebas de ejecucion real** (`tests/stress.mjs`): ~17
  programas Lua variados (closures, upvalues compartidos, varargs,
  multi-retorno, metatablas (`__index`, `__newindex`), herencia OOP,
  corutinas, recursion profunda, string lib, aritmetica/comparaciones,
  concatenacion en loop, tablas grandes) compilados con Infernus bajo
  varias semillas y ejecutados raw-vs-ofuscado con un interprete Lua real
  (`texlua`, Lua 5.3 del propio TeX Live instalado en la imagen — mismo
  rol que cumple `luau` en `tests/build.mjs`, pero sin depender de un
  binario externo que haya que instalar aparte). Se salta sin fallar si
  no hay interprete disponible. `npm test` ahora corre ambas suites.

### Sin cambios (a proposito)

- La API publica (`build(source, opts)` → `{ engine, seed, lua, stats }`),
  el formato de imagen (VLR5.1), el wire de instrucciones, el esquema de
  lanes/opMask/CFF existentes y la politica de anti-dump (`POLICY`) se
  mantienen intactos: cualquier integracion existente sigue funcionando
  igual.
- `src/vantobf/*` sigue siendo el front-end (lexer/parser) que usa
  `src/vantlite/parser.js`; no se toco.

### Notas de validacion

Al investigar la suite de stress aparecieron dos "mismatches" que
resultaron no ser bugs:

1. **`tostring` de numeros enteros-pero-float.** El motor representa
   todos los numeros como `double` (igual que Lua 5.1/Luau, que no tienen
   subtipo entero). Lua 5.3+ si distingue entero/float y le agrega `.0` a
   los floats que lucen enteros (`tostring(1.0)` → `"1.0"` en 5.3, pero
   `"1"` en 5.1/Luau). Como se probo con `texlua` (Lua 5.3), esto genera
   diffs cosmeticos que no existen en el runtime real objetivo. La suite
   de stress neutraliza esto formateando numeros con `%.14g` (el mismo
   formato que usa `lua_number2str` en 5.1), igual que haria el runtime
   real.
2. **`#` sobre tablas con huecos (`nil` en medio del constructor) es
   comportamiento indefinido en la especificacion de Lua** — cualquier
   "borde" valido es una respuesta correcta. La implementacion de tablas
   del motor y la de PUC-Lua pueden (y a veces lo hacen, con o sin estos
   cambios) devolver bordes distintos para la misma tabla con huecos; se
   confirmo que esto ya ocurria en el engine original, sin relacion con
   estos cambios.
3. `goto`/etiquetas siguen sin soportarse (error explicito del
   compilador) — limitacion preexistente, no una regresion.

Ningun cambio de esta version toca `register.js`, `compiler.js`,
`pack.js` ni `native.js`: la superficie de riesgo se mantuvo acotada a
post-procesamiento textual/criptografico sobre un programa ya compilado,
por eso la bateria de ejecucion real (68 combinaciones programa×semilla)
pasa sin una sola regresion frente al comportamiento previo.
