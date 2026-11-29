# Free mass on a real learner

P1 tested whether a tabular learner and a small MLP met the premises of the half-error identity on unread lumps. It also compared sampled missing mass and singleton counts with their exact expectations. The experiment used 64 inputs grouped into 16 lumps, four sample sizes and 200 seeds per cell. [Frozen protocol](PREREG.md)

Four of five predictions passed in the preregistered run. At eight draws, the MLP runs that interpolated and read through the lumping missed less than half the unread mass. Initialization drew from the same random stream as the label table, so the learner’s randomness was not independent of the labels as the theorem requires. Whether that caused the excursion remains unresolved. Separating the streams gave an exploratory second run. [Results and both analyses](RESULTS.md)
