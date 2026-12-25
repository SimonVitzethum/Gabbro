#![crate_type="lib"]
#[no_mangle] pub fn scaled(t:&mut [f32],x:&[f32],f:&f32){ assert!(t.len()==x.len()); for i in 0..t.len(){ t[i]+=x[i]**f } }
#[no_mangle] pub fn row(c:&mut [f32],a:&[f32],b:&[f32]){ let n=c.len(); for k in 0..a.len(){ for j in 0..n { c[j]+=a[k]*b[k*n+j]; } } }
pub struct Node{ pub dist:[f32;8], pub sum:f32 }
#[no_mangle] pub fn relax(t:&mut Node,f:&Node,w:&f32){ for i in 0..8{ t.dist[i]+=f.dist[i]**w; t.sum+=f.dist[i]; } }
#[no_mangle] pub fn edges(n:&mut [Node],es:&[(usize,usize,f32)]){ for &(a,b,w) in es { if a!=b { let [t,f]=n.get_disjoint_mut([a,b]).unwrap(); relax(t,f,&w) } } }
