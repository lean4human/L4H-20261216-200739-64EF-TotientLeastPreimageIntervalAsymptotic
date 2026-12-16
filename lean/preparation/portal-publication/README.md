# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s least-preimage interval count for totient values

## Original statement

    Let $\varphi$ be Euler’s totient function, let $\mathcal V=\{\varphi(n):n\in\mathbb Z_{>0}\}$, and for $v\in\mathcal V$ let $\ell(v)=\min\{n\in\mathbb Z_{>0}:\varphi(n)=v\}$. Write $V(x)=\#\{v\in\mathcal V:v\le x\}$. Erdős asked for an estimate of
    $$N_k^{<}(x)=\#\{v\in\mathcal V:v<x,\ kx<\ell(v)\le(k+1)x\}.$$
    
    For each fixed positive integer $k$, put
    $$f_k(r)=\min\{1,(k+1)/r\}-\min\{1,k/r\}\quad(r\ge1),\qquad S(x)=\frac{x}{\log x}G_m.$$
    The phase $\theta=\theta(x)$, the scale and the arithmetic coefficients are defined below. Prove that $A_H(f_k;s)$ converges uniformly for $s\in[0,1)$ to $A(f_k;s)$, and that
    $$\lim_{x\to+\infty}\left(\frac{N_k^{<}(x)}{S(x)}-A(f_k;\theta(x))\right)=0.$$
    
    If there exists $d\in\mathcal V$ with $\ell(d)>kd$, prove that $A(f_k;s)$ is bounded above and bounded away from zero uniformly for $s\in[0,1)$, that
    $$\lim_{x\to+\infty}\frac{N_k^{<}(x)}{S(x)A(f_k;\theta(x))}=1,$$
    and that $c_k V(x)\le N_k^{<}(x)\le V(x)$ for some $c_k>0$ and all sufficiently large $x$. If no such $d$ exists, prove that $N_k^{<}(x)=0$ for every $x>0$ and $A(f_k;s)=0$ for every $s\in[0,1)$.
    
    The positive branch holds for $k=1,2$. The classification for larger $k$ remains open in the cited paper. Positivity for all positive integers $k$ is equivalent to unboundedness of $\ell(d)/d$ over $d\in\mathcal V$, the question in Erdős Problem 51.
    
    Use natural logarithms. For $j\ge1$, define $a_j$ as below and take $\rho$ to be the unique root in $(0,1)$ of the displayed series equation. Define the remaining scale parameters by
    
    $$a_j=(j+1)\log(j+1)-j\log j-1,\qquad \sum_{j=1}^{\infty} a_j\rho^j=1.$$
    $$\lambda=\log(1/\rho),\qquad \gamma=\left(\sum_{j=1}^{\infty}j a_j\rho^j\right)^{-1}.$$
    $$g_0=1,\qquad g_j=\sum_{d=1}^{j}a_d g_{j-d}\quad(j\ge1).$$
    $$B=\log\log x,\qquad \psi(B)=\frac{\log B-\log\log B}{\lambda},\qquad m=\lfloor\psi(B)\rfloor,\qquad \theta=\psi(B)-m.$$
    $$G_j=\frac{B^j}{j!\prod_{i=1}^{j}g_i}.$$
    
    For $s\in[0,1)$ and sufficiently large integers $H$, let $P=\lfloor\log\log H\rfloor$ and $\alpha_s=\lambda e^{\lambda s}$. A tail witness $\eta=((Q_h)_{P\le h<H},b)$ consists of primes $Q_h$ and a positive integer $b$. Write $v_h=\log\log Q_h$ and let $P^+(b)$ be the largest prime factor of $b$, with $P^+(1)=1$. The witness satisfies
    
    $$0.9\,\alpha_s h\rho^{-h}\le v_h\le 1.1\,\alpha_s h\rho^{-h}\qquad(P\le h<H).$$
    $$\sum_{l=P}^{h-1}a_{h-l}v_l\le (1+10^{-4}e^{-h/40})v_h\qquad(P\le h<H).$$
    $$P^+(b)\le Q_P,\qquad \log b\le \exp(2\alpha_s P\rho^{-P}).$$
    
    Set $w(\eta)=b\prod_{h=P}^{H-1}Q_h$. Let $W_{H,s}(d)$ be the set of such witnesses with $\varphi(w(\eta))=d$. For $h\ge H$, set $D(h,\eta)=\sum_{l=P}^{H-1}a_{h-l}v_l$. Define the weighted coefficient by
    
    $$\begin{aligned}
    A_H(f_k;s)={}&\rho^{H(H-1)/2}\left(\frac{\gamma}{\alpha_s}\right)^H
    \sum_{\substack{d\in\mathcal V\\W_{H,s}(d)\ne\varnothing}}\frac{f_k(\ell(d)/d)}{d}
    \sum_{\varnothing\ne T\subseteq W_{H,s}(d)}(-1)^{|T|-1}\\
    &\quad{}\times\exp\!\left(-\frac{\gamma}{\alpha_s}\sum_{h=H}^{\infty}\rho^h\max_{\eta\in T}D(h,\eta)\right).
    \end{aligned}$$
    $$A(f_k;s)=\lim_{H\to\infty} A_H(f_k;s).$$

## Source or original work

    Paul Erdős, Some unconventional problems in number theory, Astérisque 61 (1979), printed p. 80, PDF p. 9.

## Definitions and assumptions

    The totient is evaluated at positive integers. The integer $k\ge1$ is fixed, the real cutoff $x>0$ tends to $+\infty$, and the scale uses natural logarithms.
