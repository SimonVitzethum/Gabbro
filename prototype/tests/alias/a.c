#include <stddef.h>
void scaled(float *t, const float *x, const float *f, size_t n){ for(size_t i=0;i<n;i++) t[i]+=x[i]**f; }
void scaled_r(float *restrict t, const float *restrict x, const float *restrict f, size_t n){ for(size_t i=0;i<n;i++) t[i]+=x[i]**f; }
void row(float *c,const float *a,const float *b,size_t n,size_t m){ for(size_t k=0;k<m;k++) for(size_t j=0;j<n;j++) c[j]+=a[k]*b[k*n+j]; }
void row_r(float *restrict c,const float *restrict a,const float *restrict b,size_t n,size_t m){ for(size_t k=0;k<m;k++) for(size_t j=0;j<n;j++) c[j]+=a[k]*b[k*n+j]; }
struct node{ float dist[8]; float sum; };
void relax(struct node *t,const struct node *f,const float *w){ for(int i=0;i<8;i++){ t->dist[i]+=f->dist[i]**w; t->sum+=f->dist[i]; } }
void relax_r(struct node *restrict t,const struct node *restrict f,const float *restrict w){ for(int i=0;i<8;i++){ t->dist[i]+=f->dist[i]**w; t->sum+=f->dist[i]; } }
