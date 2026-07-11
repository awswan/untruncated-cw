# Theorem: $S^2 \vee S^2$ is not $n$-truncated for any $n$ (in HoTT)

**Statement.** In homotopy type theory, the finite CW complex $W := S^2 \vee S^2$ satisfies: for every $m \ge 2$, $\pi_m(W)$ has a $\mathbb{Z}$ direct summand. Hence $W$ is not an $n$-type for any $n$.

**Strategy.** Exhibit, for each $m \ge 2$, a pointed retract $\Omega S^m \trianglelefteq \Omega W$, by an induction whose step is a finitary retract argument. No James construction, no sequential colimits, no connectivity hypotheses; all lemmas hold for arbitrary pointed types.

## Conventions

All types are pointed; maps and homotopies are pointed. $\Omega$, $\Sigma$, $\wedge$, $\vee$, $\mathrm{fib}$, $\mathrm{cofib}$ as usual. Half-smash: $G \ltimes Y := \mathrm{cofib}\big(G \xrightarrow{g \mapsto (g, y_0)} G \times Y\big)$; write $[g,y]$ for its points, $\mathrm{pr} : G \ltimes Y \to Y$ the projection, $c : G \ltimes Y \to G \wedge Y$ the quotient (collapsing $[e, y]$).

$A \trianglelefteq B$ means $A$ is a pointed retract of $B$: there are $s : A \to B$, $r : B \to A$, $r \circ s \sim \mathrm{id}_A$. Retracts compose, and are preserved by any pointed functor (in particular $\Omega$, $\Sigma$, $- \wedge Y$, $\Sigma Y \vee -$) and by $\pi_k$.

$\eta_X : X \to \Omega\Sigma X$ and $\epsilon_Z : \Sigma\Omega Z \to Z$ denote the unit and counit of the adjunction $(\Sigma A \to_\ast B) \simeq (A \to_\ast \Omega B)$; $\widehat{f} : A \to \Omega B$ is the adjoint of $f : \Sigma A \to B$. For $f : \Sigma A \to Z$ and $g : \Sigma A \to Z$, the co-H sum $f \boxplus g : \Sigma A \to Z$ is the adjoint of $a \mapsto \widehat{f}(a) \cdot \widehat{g}(a)$.

## Known results used without proof

1. Flattening/descent for pushouts.
2. Total spaces of fiberwise equivalences agree; $\Omega$ commutes with $\mathrm{fib}$.
3. The triangle identity $\epsilon_{\Sigma X} \circ \Sigma\eta_X \sim \mathrm{id}_{\Sigma X}$.
4. $\Omega h$ is a loop homomorphism up to homotopy; $\widehat{f \circ \Sigma u} \sim \widehat{f} \circ u$; $\widehat{h \circ f} \sim \Omega h \circ \widehat{f}$; $\widehat{f \boxplus g} \sim \widehat{f} \cdot \widehat{g}$ pointwise.
5. $S^a \wedge S^b \simeq S^{a+b}$; $(\Sigma X) \wedge Y \simeq \Sigma(X \wedge Y)$; $S^1$ is $0$-connected (not needed below, listed only for context).
6. $\pi_n(S^n) \cong \mathbb{Z}$ for $n \ge 1$.
7. If $X$ is an $n$-type then $\pi_m(X) = 0$ for all $m > n$; a retract of groups is a direct summand.

## Lemma 1 (sectioned map)

If $q : E \to Z$ has a pointed section $\sigma$, then $\Omega\,\mathrm{fib}(q) \trianglelefteq \Omega E$.

*Proof.* Identify $\Omega\,\mathrm{fib}(q) \simeq \mathrm{fib}(\Omega q)(\mathrm{refl})$. Section: $s(\omega, w) := \omega$ (i.e. $\Omega$ of the fiber inclusion). Retraction: $r(\omega) := \big(\omega \cdot \Omega\sigma(\Omega q\,\omega)^{-1},\, w_\omega\big)$, where $w_\omega$ is the canonical witness that $\Omega q$ of this loop is $\mathrm{refl}$, built from $\Omega(q\sigma) \sim \mathrm{id}$. For $\omega$ with $\Omega q\,\omega = \mathrm{refl}$ the correction term is $\Omega\sigma(\mathrm{refl})^{-1} = \mathrm{refl}$, so $r \circ s \sim \mathrm{id}$ by path algebra. $\square$

## Lemma 2 (fiber of the pinch)

$\mathrm{fib}\big(\Sigma X \vee \Sigma Y \xrightarrow{q := (\mathrm{id},\ast)} \Sigma X\big) \simeq \Sigma\big(\Omega\Sigma X \ltimes Y\big)$.

*Proof.* Flatten the family $w \mapsto (q\,w = \mathrm{pt})$ over the pushout $\Sigma X \sqcup_{\mathbf 1} \Sigma Y$: over $\Sigma X$ the total space is contractible; over $\Sigma Y$ the family is constant at $\Omega\Sigma X$, with total space $\Sigma Y \times \Omega\Sigma X$; the gluing identifies the basepoint fibers. Hence
$$\mathrm{fib}(q) \simeq \mathbf 1 \sqcup_{\Omega\Sigma X} \big(\Sigma Y \times \Omega\Sigma X\big) = \Omega\Sigma X \ltimes \Sigma Y.$$
Finally $G \ltimes \Sigma Y \simeq \Sigma(G \ltimes Y)$, because $G \times -$ and $\mathrm{cofib}$ preserve pushouts, so $G \ltimes -$ commutes with $\Sigma Y = \mathbf 1 \sqcup_Y \mathbf 1$ (using $G \ltimes \mathbf 1 = \mathbf 1$). $\square$

## Lemma 3 (half-smash splitting)

For all pointed $G, Y$: $\quad \Sigma Y \vee \Sigma(G \wedge Y) \ \trianglelefteq\ \Sigma(G \ltimes Y)$.

*Proof.* Write $\eta := \eta_{G \ltimes Y}$.

Retraction: $r' := (\iota_1 \circ \Sigma\,\mathrm{pr}) \boxplus (\iota_2 \circ \Sigma c)$, so pointwise $\widehat{r'}[g,y] = \Omega\iota_1\big(\eta_Y\, y\big) \cdot \Omega\iota_2\big(\eta_{G\wedge Y}(g \wedge y)\big)$.

Section: $s' := \langle \Sigma\sigma_0,\ t \rangle$ on the wedge, where $\sigma_0(y) := [e, y]$, and $t : \Sigma(G \wedge Y) \to \Sigma(G \ltimes Y)$ is the adjoint of the **difference map**
$$d : G \wedge Y \to \Omega\Sigma(G \ltimes Y), \qquad d(g \wedge y) := \eta[e,y]^{-1} \cdot \eta[g,y],$$
which is well defined on the smash because $d$ is canonically constant on $G \vee Y$: for $g = e$ it cancels; for $y = y_0$ both factors are $\eta(\mathrm{pt})$.

Check $r' \circ s' \sim \mathrm{id}$ summand-wise, adjointly:

- On $\Sigma Y$: $\widehat{r' \circ \Sigma\sigma_0}(y) = \widehat{r'}[e,y] = \Omega\iota_1(\eta_Y y) \cdot \Omega\iota_2(\eta(e \wedge y)) \sim \widehat{\iota_1}(y)$, since $e \wedge y = \mathrm{pt}$.
- On $\Sigma(G \wedge Y)$: since $\Omega r'$ is a loop homomorphism,
$$\widehat{r' \circ t}(g \wedge y) = \widehat{r'}[e,y]^{-1} \cdot \widehat{r'}[g,y] = \big(\Omega\iota_1 \eta_Y y\big)^{-1} \cdot \Omega\iota_1 \eta_Y y \cdot \Omega\iota_2\,\eta_{G\wedge Y}(g \wedge y) \sim \widehat{\iota_2}(g \wedge y),$$
using $e \wedge y = \mathrm{pt}$ in the first factor and cancellation. $\square$

## Lemma 4 (triangle identity as a retract)

$\Sigma X \trianglelefteq \Sigma\Omega\Sigma X$, via $s = \Sigma\eta_X$, $r = \epsilon_{\Sigma X}$. Immediate from the triangle identity.

## Engine

For all pointed $X, Y$:
$$\Omega\big(\Sigma Y \vee \Sigma(X \wedge Y)\big) \ \trianglelefteq\ \Omega\big(\Sigma X \vee \Sigma Y\big).$$

*Proof.* Let $G := \Omega\Sigma X$. Chain of retracts:
1. $\Sigma(X \wedge Y) \simeq (\Sigma X) \wedge Y \trianglelefteq (\Sigma G) \wedge Y \simeq \Sigma(G \wedge Y)$ — Lemma 4 smashed with $Y$.
2. $\Sigma Y \vee \Sigma(X \wedge Y) \trianglelefteq \Sigma Y \vee \Sigma(G \wedge Y) \trianglelefteq \Sigma(G \ltimes Y)$ — Lemma 3.
3. $\Omega\Sigma(G \ltimes Y) \simeq \Omega\,\mathrm{fib}(q) \trianglelefteq \Omega(\Sigma X \vee \Sigma Y)$ — Lemma 2, then Lemma 1 applied to the pinch $q$ with its section $\iota_1$.

Apply $\Omega$ to step 2 and compose with step 3. $\square$

## Induction

**Claim.** $\Omega(S^2 \vee S^m) \trianglelefteq \Omega(S^2 \vee S^2)$ for every $m \ge 2$.

*Proof.* Induction on $m$. Base $m = 2$: identity. Step: apply the Engine to $S^2 \vee S^m = \Sigma S^{m-1} \vee \Sigma S^1$ with $X := S^{m-1}$, $Y := S^1$:
$$\Omega\big(S^2 \vee \Sigma(S^{m-1} \wedge S^1)\big) = \Omega\big(S^2 \vee S^{m+1}\big) \ \trianglelefteq\ \Omega\big(S^2 \vee S^m\big),$$
using $S^{m-1} \wedge S^1 \simeq S^m$. Compose with the inductive hypothesis. (The Engine consumes the summand it pinches onto — here the high sphere — and regenerates the other; so $S^2$ survives each round while the dimension climbs by one.) $\square$

## Conclusion

For each $m \ge 2$, compose the wedge-pinch retract $\Omega S^m \trianglelefteq \Omega(S^2 \vee S^m)$ (section: $\Omega\iota_2$; retraction: $\Omega$ of the pinch) with the Claim:
$$\Omega S^m \ \trianglelefteq\ \Omega\big(S^2 \vee S^2\big).$$
Apply $\pi_{m-1}$: $\ \mathbb{Z} \cong \pi_m(S^m)$ is a retract, hence a direct summand, of $\pi_m(S^2 \vee S^2)$.

If $S^2 \vee S^2$ were an $n$-type, then $\pi_m(S^2 \vee S^2) = 0$ for all $m > n$ (and any $n$-type with $n < 1$ is in particular a $1$-type), contradicting the above at $m = \max(n+1, 2)$. Hence $S^2 \vee S^2$ is not $n$-truncated for any $n$. $\blacksquare$

**Remark.** Unrolling the induction, the $\mathbb{Z}$ in $\pi_m$ is generated by the left-normed Whitehead bracket $[\dots[[\iota_2,\iota_1],\iota_1],\dots,\iota_1]$ of weight $m-1$.
