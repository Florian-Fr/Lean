// Each diagram has a complete, visible initial state before this script runs.
(() => {
  for (const figure of document.querySelectorAll('[data-example]')) {
    const controls = figure.querySelector('.example-controls');
    const input = controls.querySelector('input, select');
    const panels = figure.querySelectorAll('[data-choice]');
    const value = figure.querySelector('.example-result strong');
    const caption = figure.querySelector('.example-result span');
    const show = () => {
      const active = panels[Number(input.value)];
      for (const panel of panels) panel.hidden = panel !== active;
      value.textContent = active.dataset.choice;
      caption.textContent = active.dataset.caption;
      if (input.type === 'range') input.setAttribute('aria-valuetext', active.dataset.choice);
    };
    input.addEventListener('input', show);
    controls.querySelector('[data-reset]').addEventListener('click', () => {
      input.value = figure.dataset.initial;
      show();
      input.focus();
    });
    show();
    controls.hidden = false;
  }
})();
