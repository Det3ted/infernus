// Lazy decode de prototipos: cada proto guarda su longitud en el blob; se decodifica
// solo cuando su closure se crea por primera vez (port de VLR2 -> VLR3).
// Contrato fase 3:
//   packProtos(tree)    -> blob con longitudes y offsets
//   makeRuntime(blob)   -> runtime que expone getProto(index) con cache on-demand
module.exports = {};
