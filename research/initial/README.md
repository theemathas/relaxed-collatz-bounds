# Initial research snapshot

This directory contains a ChatGPT-generated research draft and finite checks from December 26, 2026. The claims are provisional. The paper, Lean project and window data are external.

Upstream is https://github.com/Leeham06972452/relaxed-collatz-conjecture at c647b37ea852839c70535d32f80eba1755bf1cbe. Set RELAXED_COLLATZ_UPSTREAM to the absolute path of that checkout. From this directory, run the following with GNU C++17 and Python 3.12.

    sh run.sh > /tmp/relaxed-output.txt
    diff -u expected-output.txt /tmp/relaxed-output.txt

The driver checks the Git blob ID of upstream windows.txt before use. The finite checks cover only the extra lemmas in Proof.md. Run the upstream Lean audit separately.
