import assert from 'node:assert/strict'
import {readAt,spectrum,law,ratio,noisyLaw,tv,witness,draws} from '../lib/assembly-model.mjs'
assert.equal(readAt('ACGTA',3,4),'AAC')
assert.deepEqual(spectrum('AAAC',2),{AA:2,AC:1,CA:1})
assert.equal(ratio(witness.reads,witness.truth,witness.other,3),2)
assert.deepEqual(law('AACAG',2),law('AAGAC',2))
assert.deepEqual(law('AAAC',2),law('AAACAAAC',2))
assert.equal(ratio(['AA','AA','AA','AA','AA','AA','AC','CA'],'AAAC','AAAAAAAC',2),729/256)
for(const e of [0,.05,.2,.75,1]){
 const a=noisyLaw('AACC',2,e),b=noisyLaw('ACAC',2,e)
 assert.ok(Math.abs(Object.values(a).reduce((x,y)=>x+y,0)-1)<1e-12)
 assert.ok(e===.75?tv(a,b)<1e-12:tv(a,b)>0)
 assert.ok(tv(noisyLaw('AACAG',2,e),noisyLaw('AAGAC',2,e))<1e-12)
}
assert.deepEqual(draws('AAAC',2,8,42),draws('AAAC',2,32,42).slice(0,8))
console.log('biologists: model checks passed')
