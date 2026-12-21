// The comparison is a pair of newly authored trials. No numbers are
// evaluated here. Both texts go through the same parser and native kernel.
export function trial(source,n){
  if(!Number.isInteger(n)||n<0||n>8) throw new Error('试数取零至八。');
  const start=source.match(/^\s*(有二法焉，一曰([^。，？]+)，一曰([^。，？]+)。\s*[^。？]+。\s*[^。？]+。)/u);
  if(!start) throw new Error('试两稿时，请让两稿都从「有二法焉」和两句定义开始。');
  const [,p,a,b]=start;
  return p+'\n今有'+n+'，先'+a.trim()+'而后'+b.trim()+'，得几何？\n易其次，得几何？\n';
}
