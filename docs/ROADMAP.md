# Roadmap Infernus

- Fase 0 (HECHA): scaffold, arquitectura y contratos de los 5 pilares.
- Fase 1: nucleo. IR propio + tabla de opcodes de la VM + lowering con copy
  propagation y peepholes (port desde kingmor-lua/register.js).
- Fase 2: motor VantVM. opMask por fase + sbox inverso + runtime completo que
  ejecute el bytecode sin que el codigo original sobreviva.
- Fase 3: pool varint zigzag + lazy decode de protos (port desde vantlite).
- Fase 4: lane evolution del dispatch (port desde KMR2, kingmor_src).
- Fase 5: CFF + VM de registros compacta, con dispatcher bajo opMask.
- Fase 6: anti-tamper: checksum del bytecode descifrado al usarse, dispatch
  aleatorizado por build, policy report/corte/challenge del server.
- Fase 7: bateria de tests + verificacion luau-compile + builds de prueba para
  que el owner los pruebe en executor real.
