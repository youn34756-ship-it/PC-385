# PC-385. A fixed-length, two-stage transmitter for thermal quantum illumination

**Claim under the per-use mean-energy constraint of PC-385.** Take reflectivity η=1/4, return background B=1/100, and signal budget N=1/256. For all integers M≥1,000,000 the protocol below has equal-prior error at most exp(−M/768). Its rate exceeds the Nair–Gu parallel converse −N log(1−η/(1+B)). The official comparator accepted the registered existence theorem at L4. [Checker output](check_output.txt)

## One channel use

Use the signal |ψ(u)⟩=√(1−u)|0⟩+√u|1⟩, of mean photon number u. On each return measure the binary effect E=(I+X)/2, where X=|0⟩⟨1|+|1⟩⟨0| acts as zero on all higher levels. Since X has spectrum contained in {−1,0,1}, this is a valid effect. Label outcome E by 1. Its probability under the replacer is p₀=1/2. Under the phase-known target it is p₁=1/2+d(u), where

    d(u) = √[ηu(1−u)] / (1+B)².

Here is a derivation in the Fock convention of the problem. Write θ=η, a=√θ, q=B/(1−θ+B); the purified bath has diagonal weights (1−q)qᵇ. Only input coherence between |0⟩ and |1⟩ contributes to the return entry (0,1), by conservation of photon number on both sides of the trace over the lost mode. The common lost number is b. For input m=0 and return r=0 the amplitude is aᵇ. For m=1 and r=1 it is aᵇ⁺¹−b(1−θ)aᵇ⁻¹, with the second term omitted when b=0. The two terms arise by returning the signal photon or returning one of the b bath photons. Thus the return coherence, divided by √[u(1−u)], is

    a(1−q) [1/(1−qθ) − (1−θ)q/(1−qθ)²]
      = a(1−q)²/(1−qθ)² = a/(1+B)².

At θ=0 the return is thermal and has zero off-diagonal entries. Fresh probes and independent baths give independent Bernoulli trials whenever the same input is used, including conditional on a fixed first-stage record.

## Protocol

Set m=⌊9M/10⌋, l=M−m, and d=d(N). Transmit |ψ(N)⟩ for the first m uses. Write x for the fraction of 1 outcomes. If x≤1/2+d/10, decide absent. If x≥1/2+9d/10, decide present. In either case store the decision, send vacuum for the remaining l uses and ignore those returns. For all other x, send the u=1/2 probe on each of the remaining l uses. Decide present if the fraction of second-stage 1 outcomes is at least 1/2+d(1/2)/2.

Under either hypothesis, a wrong first-stage decision requires a one-sided displacement of at least 9d/10 from the true mean. Entering the second stage requires a one-sided displacement of at least d/10. A wrong second-stage decision on an ambiguous record requires a displacement of at least d(1/2)/2. The one-sided Bernoulli Hoeffding bound exp(−2kt²) for k trials gives

    P(wrong and decided early) ≤ exp(−2m(9d/10)²),
    P(ambiguous)               ≤ exp(−2m(d/10)²),
    P(wrong | ambiguous)      ≤ exp(−l d(1/2)²/2).

For completeness, the single-trial centered log moment generating function has value and derivative zero at zero; its second derivative is the variance of a Bernoulli variable under exponential tilting and is at most 1/4. Integration bounds the log MGF by t²/8, independence multiplies MGFs, and Markov's inequality optimized over the tilt yields the displayed one-sided bound in either direction.

The experiment uses exactly M channel calls. At each late use the unconditional mean energy is (1/2)P(ambiguous) under each hypothesis separately. This averaging over the first-stage outcomes is part of the energy condition in PC-385.

## Explicit inequalities

For M≥100, m≥89M/100 and l≥M/10. Direct rational substitution of d(u)²=ηu(1−u)/(1+B)⁴ yields

    2(89/100)(9/10)² d(N)² > 1/755,
    2(89/100)(1/10)² d(N)² > 1/61000,
    d(1/2)²/20 > 1/755.

For M≥1,000,000, exp(M/61000)>128, for instance by exp(1)>2 and M/61000>7. Hence every late use obeys its energy budget of 1/256. The early uses have mean exactly 1/256. The total error under each hypothesis is at most 2 exp(−M/755) ≤ exp(−M/768), since M(1/755−1/768)>1. Finally −log(1−t)≤t/(1−t) for 0<t<1, so the parallel rate is at most (1/256)(25/76)<1/768. All logarithms are natural.

## Isometric implementation

The binary detector can be implemented with elementary orthogonal records. Resolve the return in the basis (|0⟩+|1⟩)/√2, (|0⟩−|1⟩)/√2, |2⟩, |3⟩, … . For the first two basis vectors the output bit is respectively 1 or 0. For each higher level attach an equal superposition of two mutually orthogonal records giving bits 0 and 1. In every case also keep the full resolved basis index and the old memory in the new record. Distinct input basis vectors have orthogonal images of unit norm. Tensor each image with the next normalized probe stipulated by that record. This still defines an isometry, including on unused memory labels (use the same rule with a fixed default action there). All finite tuples of natural labels fit in the countable memory. Start with a blank record. On the last return take the effect obtained by pulling the diagonal decision projection back through the last recording isometry. The orthogonal records make the decision and the input signal energies agree with their classical averages, without supplying any hidden bath outcomes to the transmitter.

The quantitative bounds use only a vacuum–one-photon input and a two-outcome return measurement. The comparison is at the single parameter triple above. The parallel converse is from [Nair and Gu, *Fundamental limits of quantum illumination*, Eqs. 12–13](https://arxiv.org/abs/2002.12252). AI assistance was used for the construction, algebra and formalization work.
