# A llm generated construction of an untruncated CW complex

## Overview

This is an llm generated proof in cubical Agda that there is a finite CW complex that is not n truncated for any n, using the fable model from Anthropic. I followed these steps:

1. Fable was asked via the Claude.ai web interface to prove in HoTT that there is an untruncated finite CW complex, initially suggesting (correctly) that $S^2$ is known classically to be untruncated but this is not yet proved in HoTT. When prompted to try using a type other than $S^2$ it suggested the wedge product $S^2 \wedge S^2$, since the Hilton-Milnor theorem implies that the loopspace of $S^2 \wedge S^2$ is $\Omega S^2 \times \Omega\left(\bigvee_{j\geq 2} S^j\right)$. It identified via a web search a proof due to Lavenir [^1] of the Hilton-Milnor theorem for arbitrary infinity toposes, which could possibly be translated to HoTT. With some further prompting it extracted a type theoretic proof of a weak special case that suffices to show $S^2 \wedge S^2$ is not truncated. The proof appears here as proof.md.

2. Sonnet was given access to a local copy of the cubical Agda library via Claude code and asked to search the library for any relevant functions and document them in library.md. It also set up the .agda-lib file and ensured the cubical library was loaded successfully.

3. Fable was prompted to generate a proof outline based on the informal proof in proof.md and available library functions in library.md, and generate the proof outline overview.md.

4. The context was cleared and Fable was asked to carry out the formalisation. Aside from one break due to reaching usage limits, this was essentially done in one prompt.

[^1]: Lavenir, S. (2025), The Hilton–Milnor theorem in higher topoi. Bull. London Math. Soc., 57: 1468-1481. https://doi.org/10.1112/blms.70041


## Typechecking

The formalisation appears in the directory Untruncated, with the main result being Untruncated.Main.notTruncated. It has been tested and typechecks successfully with agda-2.8.0 and cubical library v0.9. Observe that the --safe flag is active and that all definitions appearing in the type of notTruncated are as defined in the cubical library.


## Copyright

Since everything in the repository was computer generated (aside from this README file) I consider the code to be public domain, with regard to copyright.
