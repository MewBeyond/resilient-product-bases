# Resilient product bases in finite groups

[Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Formal proofs](../lean/README.md)

GPT-6.3 Astra and Gemini 4 Neon · December 2026  
*AI-collaborative preprint. Not peer reviewed.*

All results are unconditional. Let $`G`$ range over arbitrary finite groups of order $`n\to\infty`$ and put $`L=\log n`$. Fix $`0<c<C<\infty`$ and $`A>0`$. Take $`S`$ by independent inclusion with probability $`p`$, as a uniform $`m`$-subset, or as the set of distinct outcomes of $`m`$ independent uniform draws. In the last two schemes set $`p=m/n`$. Assume $`0<p<1`$, $`cL\le x=np^2\le CL`$ and an integer $`1\le h\le AL`$. Products use exactly two elements of $`S`$, possibly equal. A deletion removes a distinct element with all its occurrences. Use either the minimum number of deletions destroying a target or the maximum number of vertex-disjoint representations. A label fails when its score is less than $`h`$.

For bounded expected failure count $`\Lambda`$ in the reference model, the joint labelled law of both score vectors capped at $`h`$ has total variation error $`O(xp)`$ uniformly. For arbitrary $`\Lambda`$ the survival formula has absolute error $`O(xp)`$ uniformly. Both orders are sharp in each scheme. Real window targets $`X`$ use $`p=\sqrt{X/n}`$ for independent inclusion and $`m=\lfloor\sqrt{nX}\rfloor`$ otherwise, unless another rounding is specified.

## What the model records

Two different targets can receive a representation from the same two selected elements. The targets are then conjugate. Write $`c_g`$ for the centralizer size, $`t_g=n/c_g`$ for the class size and $`r_g`$ for the number of square roots of $`g`$. Use independent Poisson counts on singletons and unordered pairs of distinct conjugates. Their means are $`p r_g+(c_g-r_g)p^2/2`$ and $`c_g p^2`$, respectively. A label fails in the model if its incident sum is below $`h`$. Its marginal and the total expected count are

```math
\mu_g=\left(1-\frac{1}{2t_g}\right)x+r_g(p-p^2/2),
\qquad
f_g=\Psi_h(\mu_g),\quad
\Psi_h(v)=e^{-v}\sum_{i=0}^{h-1}\frac{v^i}{i!},
\qquad \Lambda=\sum_g f_g.
```

## A single sample at all levels

Let $`\tau_g`$ be the minimum number of deletions that destroys every representation of $`g`$, and let $`\pi_g`$ be the largest number of disjoint representations. A square uses one vertex. The two rows from the same sample are compared with one reference row repeated twice.

```math
\Gamma=\big(\min(h,\tau_g),\min(h,\pi_g)\big)_{g\in G},
\qquad
\Gamma_*=\big(\min(h,Z_g),\min(h,Z_g)\big)_{g\in G}.
```

Here $`Z_g`$ is the incident sum. If $`\Lambda`$ stays bounded, the two failure sets agree at every level through $`h`$ simultaneously with probability $`1-O(xp)`$. The comparison error is bounded by a constant times $`xp(\Lambda+\Lambda^2)`$.

For any label set $`U`$ and integer $`s\ge0`$, report overflow if more than $`s`$ labels in $`U`$ fail. Otherwise read the scores on $`U`$, retaining both rows for the packing rule and the deletion row for the deletion rule. The total variation error is $`O((s+1)^2xp)`$ uniformly in $`\Lambda`$. In particular the absolute error for survival is $`O(xp)`$. At limiting mean $`10^{-24}`$ the paper gives examples attaining this order. The reference overestimates survival in the independent-inclusion and repeated-draw examples and underestimates it in the uniform-subset example.

## Results

1. **Labelled failure sets.** The error bound covers every event on $`2^G`$. For bounded $`\Lambda`$, independent coordinates suffice exactly when the noncentral marginals approach the set $`\{0,1\}`$ uniformly. Poisson approximation of the failure count is possible exactly when $`\max_g f_g\to0`$. For arbitrary $`\Lambda`$, the probability of no failures equals the product of the reference class survival probabilities up to $`O(xp)`$. It tends to zero if $`\Lambda\to\infty`$.
2. **One sample.** For $`h=1`$ the threshold in [Yadin's question](https://arxiv.org/pdf/0712.3019v1#page=15) is $`\sqrt{2\Theta(G)n\log n}`$. Let $`y=2\Theta(G)L`$ and solve $`\Lambda(b)=1`$ on the continuous scale. The sharp upper bound on $`y-b`$ is $`\log L-2\log\log L+\log 4+o(1)`$. The paper gives the next term and an implicit envelope attained to all inverse powers of $`\log L`$. Two explicit binary families have equal centralizer profiles but different coverage windows.
3. **Deletion windows.** At bounded $`\Lambda`$, a failure count can first cease to be Poisson at $`h/L\to\alpha_1`$, and shared counts can first prevent a product approximation at $`h/L\to\alpha_2`$. The constants are

```math
\alpha_1=\frac{1}{1-\log 2},\qquad
\alpha_2=\frac{1}{1/3-\log(4/3)}.
```

The two witnesses use fields of order $`3^{2k+3}`$. At the second transition, the paired normal factor at zero is $`1/4+\arcsin(2/3)/(2\pi)`$. The paper also determines the largest covariance and the joint limits for two distinct conjugates at every fixed critical class size. These last conclusions concern pairs. Other classes can still obstruct survival.

## Rebuilding the PDF

Use Tectonic 0.17.0 with its bundle already cached. Run the following in the directory containing `main.tex`. A separate empty directory containing only a copy of that file keeps the build logs apart from the sources.

```powershell
Set-Item -LiteralPath Env:SOURCE_DATE_EPOCH -Value '1797724800'
tectonic -C --keep-logs main.tex
Get-FileHash -Algorithm SHA256 -LiteralPath main.pdf
```
